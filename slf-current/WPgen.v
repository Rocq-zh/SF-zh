(** * WPgen: 最弱前置条件生成器 *)

Set Implicit Arguments.
From SLF Require Import WPsem.

Implicit Types f : var.
Implicit Types b : bool.
Implicit Types v : val.
Implicit Types h : heap.
Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.

(* ################################################################# *)
(** * 第一遍概览 *)

(** 上一章引入了名为 [wp] 的谓词，用于描述项 [t] 相对于给定【后置条件|Postcondition】
    [Q] 的【最弱前置条件|Weakest Precondition】。 *)

(** 最弱前置条件 [wp] 由等价关系刻画：[H ==> wp t Q] 当且仅当 [triple t H Q]。
    我们证明了「wp 风格」的推理规则，例如：

    wp t1 (fun r => wp t2 Q) ==> wp (trm_seq t1 t2) Q

    本章将引入一个名为 [wpgen] 的函数，用于【计算】项的最弱前置条件。 *)

(** [wpgen t Q] 的值在项 [t] 的结构上递归定义，它计算出逻辑上等价于 [wp t Q]
    的公式。[wp] 与 [wpgen] 的根本区别在于：[wp t Q] 是一个需要通过应用推理规则
    来推理的谓词，而 [wpgen t Q] 是一个只需【展开】其定义即可推理的谓词。
    （读者在阅读本章后续内容后，会更清楚这句话的含义。）

    [wp] 与 [wpgen] 的另一个关键区别在于，[wpgen] 生成的公式不再引用程序语法。
    具体而言，计算 [wpgen t Q] 时，[wp t Q] 形式的语句中项 [t] 所涉及的所有程序变量
    都会被替换为 Rocq 变量。消除程序变量的好处在于，操作 [wpgen] 生成的公式时
    无需化简形如 [subst x v t2] 的替换；相反，Rocq 的 beta 归约机制会自动对
    Rocq 变量执行替换。

    读者过去可能听说过「【最弱前置条件生成器|Weakest Precondition Generator】」这一术语。
    这类生成器通常以带有所有函数【规约|Specification】和【循环不变式|Loop Invariant】
    注解的程序作为输入，生成一组【证明义务|Proof Obligation】，验证这些证明义务即可断定
    代码确实满足其逻辑注解。与之不同，[wpgen] 计算的最弱前置条件适用于一段代码本身，
    不依赖于任何规约或不变式。更准确地说，[wpgen t Q] 的计算将后置条件 [Q] 视为抽象变量。

    从高层来看，[wpgen] 是在【分离逻辑|Separation Logic】中改善交互式证明体验的关键要素。
    前两章介绍的 x-策略正是构建在 [wpgen] 之上的。本章的核心内容是展示：

    - 如何在 Rocq 中将 [wpgen t Q] 定义为递归函数，
    - 如何在该定义中集成对【框架规则|Frame Rule】的支持，
    - 如何使用 [wpgen] 开展实际证明。

  「第一遍概览」的其余部分将从高层介绍构造 [wpgen] 的各个步骤。形式化定义与
  x-策略的搭建将在「更多细节」一节中展开，局部函数的处理则放在「可选材料」一节。

  本章可能是本课程中技术性最强的一章。若读者觉得难以完整跟进全章内容，
  在读完「第一遍概览」之后的任意位置都可安全跳至下一章。 *)

(* ================================================================= *)
(** ** [wpgen] 的基本结构 *)

(** 作为初步近似，[wpgen t Q] 定义为一个对其参数 [t] 进行模式匹配的递归函数，
    并在每种情况下生成相应的【堆谓词|Heap Predicate】。该定义在某种程度上模仿了
    [wp] 的推理规则。我们先展示该定义的模式，随后再加以说明。

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      | trm_val v => Q v
      | trm_var x => \[False]
      | trm_app v1 v2 => \exists H, H \* \[triple t H Q]
      | trm_let x t1 t2 => wpgen t1 (fun v => wpgen (subst x v t2) Q)
      ...
      end.
*)
(** 回顾上一章，规则 [wp_val] 断言 [Q v] 蕴含 [wp (trm_val v) Q]。于是，
    [wpgen (trm_val v) Q] 就定义为 [Q v]。

    同理，规则 [wp_let] 断言 [wp t1 (fun v => wp (subst x v t2) Q)] 蕴含
    [wp (trm_let x t1 t2) Q]。于是，[wpgen (trm_let x t1 t2) Q] 就定义为
    [wpgen t1 (fun v => wpgen (subst x v t2) Q)]，即与 [wp_let] 中的表达式相同，
    只是将 [wp] 换成了 [wpgen]。

    一个有趣的情况是 [wgen (trm_var x) Q]。关于变量没有 [wp] 推理规则，因为它们对应
    卡住的项。为了反映 [wgen (trm_var x) Q] 无法导出这一事实，我们将其定义为
    [\[False]]。

    最后一个关键情况是函数调用。考虑一个由函数应用 [trm_app v1 v2] 构成的项 [t]。
    应如何定义 [wpgen (trm_app t1 t2) Q]？我们需要将其定义为某个堆谓词（称之为 [H]），
    使得函数调用 [trm_app t1 t2] 接受 [H] 作为【前置条件|Precondition】、[Q] 作为
    后置条件。换言之，[wpgen (trm_app t1 t2) Q] 的定义应是满足 [triple t H Q]
    的堆谓词 [H]。由于我们不知道这个 [H] 具体是什么，只需对其做存在量化。由此便得到
    [wpgen (trm_app t1 t2) Q] 的定义：[\exists H, H \* \[triple t H Q]]。 *)

(** 要得到 [wpgen] 的实际定义，我们需要分四步对上述定义进行精化。 *)

(* ================================================================= *)
(** ** 第 1 步：将 [wpgen] 改为项上的递归函数 *)

(** 第一步，我们修改定义使其成为【结构上递归|Structurally Recursive】的函数。
    事实上，上面递归调用 [wpgen (subst x v t2)] 的实参并非 [trm_let x t1 t2] 的
    严格子项，因此 Rocq 会拒绝这个原始定义。

    为解决此问题，我们将定义改为 [wpgen E t Q] 的形式，其中 [E] 表示将变量绑定到值的
    【关联列表|Association List】。其意图是让 [wpgen E t Q] 计算将 [E] 中所有绑定
    替换入 [t] 后所得项的最弱前置条件。这一替换后的项由操作 [isubst E t] 描述，
    其形式化定义将在本章稍后给出。

    更新后的定义如下所示。注意在遍历 [trm_let x t1 t2] 时，语境 [E] 扩展为
    [(x,v)::E]；还要注意在到达变量 [x] 时，会在语境 [E] 中查找 [x] 以取回绑定到
    [x] 的值。

    Fixpoint wpgen (E:ctx) (t:trm) (Q:val->hprop) : hprop :=
      match t with
      | trm_val v => Q v
      | trm_var x =>
           match lookup x E with
           | Some v => Q v
           | None => \[False]
           end
      | trm_app v1 v2 => \exists H, H \* \[triple (isubst E t) H Q]
      | trm_let x t1 t2 => wpgen E t1 (fun v => wpgen ((x,v)::E) t2 Q)
      ...
      end.
*)

(* ================================================================= *)
(** ** 第 2 步：重构 [wpgen] 以立即对项进行模式匹配 *)

(** 第二步，我们微调定义，将接收后置条件作为参数的 [fun (Q:val->hprop)] 移入
    模式匹配的每个分支内部。这样做的目的是明确表明 [wpgen E t] 可以在不知道 [Q]
    的情况下完成计算。在下面的定义中，[formula] 是类型 [(val->hprop)->hprop]
    的简写，这正是 [wpgen E t] 的类型。

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      match t with
      | trm_val v =>  fun (Q:val->hprop) => Q v
      | trm_var x =>  fun (Q:val->hprop) =>
           match lookup x E with
           | Some v => Q v
           | None => \[False]
           end
      | trm_app t1 t2 => fun (Q:val->hprop) =>
                            \exists H, H \* \[triple (isubst E t) H Q]
      | trm_let x t1 t2 => fun (Q:val->hprop) =>
                              wpgen E t1 (fun v => wpgen ((x,v)::E) t2 Q)
      ...
      end.
*)

(* ================================================================= *)
(** ** 第 3 步：使用辅助定义重构 [wpgen] *)

(** 第三步，我们引入辅助定义以提升 [wpgen] 输出的可读性。例如，我们令 [wpgen_val v]
    作为 [fun (Q:val->hprop) => Q v] 的简写；同理，令 [wpgen_let F1 F2] 作为
    [fun (Q:val->hprop) => F1 (fun v => F2 Q)] 的简写，其中 [v] 可在 [F2] 中出现。
    借助这些辅助定义，[wpgen] 可以改写如下。

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      match t with
      | trm_val v => wpgen_val v
      | trm_var x => wpgen_var E x
      | trm_app t1 t2 => wpgen_app (isubst E t)
      | trm_let x t1 t2 => wpgen_let (wpgen E t1) (fun v => wpgen ((x,v)::E) t2)
      ...
      end.
*)
(** 为 [wpgen] 引入的每个辅助定义都配有自定义【记法|Notation】，从而美观地展示
    [wpgen] 的输出。例如，记法 [Let' v := F1 in F2] 表示 [wpgen_let F1 (fun v => F2)]。
    凭借这一记法，对类型为 [trm] 的 Rocq 源项 [Let x := t1 in t2] 计算 [wpgen]
    后，得到的是类型为 [formula] 的 Rocq 表达式，并显示为 [Let' x := F1 in F2]。

    得益于这些辅助定义与记法，[wpgen] 输出的公式读起来非常接近输入的源项。
    正如前两章（[Basic] 与 [Repr]）所展示的，这样做的好处在于
    可以轻松地将证明义务与它们所源自的源代码对应起来。 *)

(* ================================================================= *)
(** ** 第 4 步：为 [wpgen] 增添结构规则支持 *)

(** 第四步，我们进一步精化 [wpgen] 的定义，使其内在地支持应用逻辑的
    【结构规则|Structural Rules】，即框架规则与【后果规则|Rule of Consequence】。
    为此，我们精心构造一个名为 [mkstruct] 的谓词，并将其插入每次 [wpgen] 调用
    （包括所有递归调用）输出的最外层。换言之，后续 [wpgen] 的定义具有如下结构。

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct (match t with
                | trm_val v => ...
                | ...
                end).
*)
(** 暂且不深入细节，谓词 [mkstruct] 是一个类型为 [formula->formula] 的函数，
    它抓住了上一章介绍的 wp 风格后果-框架规则 [wp_conseq_frame] 的精髓。
    该规则断言：[Q1 \*+ H ===> Q2] 蕴含 [(wp t Q1) \* H ==> (wp t Q2)]。 *)

(** 至此，我们通往 [wpgen] 定义的简要旅程告一段落。要在实践中开展证明，
    还需要陈述若干引理并定义「x-策略」，以辅助用户操作 [wpgen] 生成的公式。
    最终，终端用户只需像前两章那样使用「x-策略」，完全无需了解 [wpgen] 的内部定义。

    「更多细节」一节将重温上述总结中的全部四个步骤，并详细讲解所涉及的所有
    Rocq 定义。 *)

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 各项构造的 [wpgen] 定义 *)

(** 函数 [wpgen] 计算出一个与 [wp] 含义相同的堆谓词。本质上，[wpgen] 是一个
    递归函数，与 [wp] 一样接收项 [t] 和后置条件 [Q]，生成堆谓词。该函数按项 [t]
    的结构递归定义，其基本形状如下：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      | trm_val v => ..
      | trm_seq t1 t2 => ..
      | trm_let x t1 t2 => ..
      | trm_var x => ..
      | trm_app t1 t2 => ..
      | trm_fun x t1 => ..
      | trm_fix f x t1 => ..
      | trm_if v0 t1 t2 => ..
      end.

    我们的首要目标是弄清如何为每个项构造子填充省略号。指导我们的意图是 [wpgen]
    的【可靠性|Soundness】定理，其形式如下：

      wpgen t Q ==> wp t Q
*)
(** 该【蕴含式|Entailment】特别表明，若能确立形如 [H ==> wpgen t Q] 的命题，
    则可由此推导出 [H ==> wp t Q]，而后者等价于 [triple t H Q]。因此，[wpgen]
    可视为确立三元组的实用工具。

    反方向的蕴含，即 [wp t Q ==> wpgen t Q]，对应【完备性|Completeness】定理。
    完备性超出本课程范围。本章末尾的「历史注记」一节对此问题略有评述。 *)

(* ----------------------------------------------------------------- *)
(** *** 值的 [wpgen] 定义 *)

(** 首先考虑值 [v] 的情况。回顾最弱前置条件风格的值推理规则。 *)

Parameter wp_val : forall v Q,
  Q v ==> wp (trm_val v) Q.

(** [wpgen] 的可靠性定理要求蕴含式 [wpgen (trm_val v) Q ==> wp (trm_val v) Q]
    成立。

    根据规则 [wp_val]，要满足此蕴含式，只需将 [wpgen (trm_val v) Q] 定义为 [Q v]。

    具体而言，第一处省略号填充如下：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      | trm_val v => Q v
      ...
*)

(* ----------------------------------------------------------------- *)
(** *** 函数的 [wpgen] 定义 *)

(** 考虑函数定义 [trm_fun x t] 的情况。回顾函数的 [wp] 推理规则与值的规则非常相似。 *)

Parameter wp_fun : forall x t1 Q,
  Q (val_fun x t1) ==> wp (trm_fun x t1) Q.

(** 循此规则，我们将 [wpgen (trm_fun x t1) Q] 定义为 [Q (val_fun x t1)]。
    对于递归函数同理，将 [wpgen (trm_fix f x t1) Q] 定义为 [Q (val_fix f x t1)]。

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_fun x t1   => Q (val_fun x t1)
      | trm_fix f x t1 => Q (val_fix f x t1)
      ...
*)

(** 这里自然会产生一个有趣的问题：为何 [wpgen (trm_fun x t1) Q] 不对 [t1] 触发
    [wpgen] 的递归调用？详细解答见本章最后一节（模块 [WPgenRec]）。简短回答如下：

    - 技术上并不需要递归进入局部函数的函数体，因为用户并不会因此丧失任何对局部函数
      进行推理的能力；
    - 不过递归进入局部函数体也有好处，它可以省去用户为每个局部函数手动调用 [xwp]
      策略的麻烦。
*)

(* ----------------------------------------------------------------- *)
(** *** 序列的 [wpgen] 定义 *)

(** 回顾序列 [trm_seq t1 t2] 的 [wp] 推理规则。 *)

Parameter wp_seq : forall t1 t2 Q,
  wp t1 (fun v => wp t2 Q) ==> wp (trm_seq t1 t2) Q.

(** 我们的意图是让 [wpgen] 具有与 [wp] 相同的语义。因此，我们期望
    [wpgen (trm_seq t1 t2) Q] 的定义具有与 [wp t1 (fun v => wp t2 Q)] 相似的形状。

    由此，我们将 [wpgen (trm_seq t1 t2) Q] 定义为 [wpgen t1 (fun v => wpgen t2 Q)]。
    [wpgen] 的定义扩展如下：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_seq t1 t2 => wpgen t1 (fun v => wpgen t2 Q)
      ...
*)

(* ----------------------------------------------------------------- *)
(** *** Let-绑定的 [wpgen] 定义 *)

(** Let-绑定的情况与序列类似，区别仅在于它涉及替换。回顾 [wp] 规则： *)

Parameter wp_let : forall x t1 t2 Q,
  wp t1 (fun v => wp (subst x v t2) Q) ==> wp (trm_let x t1 t2) Q.

(** 我们按如下方式填充省略号：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_let x t1 t2 => wpgen t1 (fun v => wpgen (subst x v t2) Q)
      ...
*)
(** 注意在上述定义中，第二次递归调用作用于 [subst x v t2]，它并非 [t] 的严格子项。
    如前所述，这种递归模式促使我们引入【替换语境|Substitution Context】 [E]，
    将替换计算推迟到递归的叶子处执行。 *)

(* ----------------------------------------------------------------- *)
(** *** 变量的 [wpgen] 定义 *)

(** 我们此前并未见过用于确立程序变量三元组 [triple (trm_var x) H Q] 的推理规则。
    确实，[trm_var x] 是一个卡住的项：执行它不会产生任何输出。源项当然可以包含
    程序变量，但所有这些变量都应在执行到达它们之前被替换掉。

    对于函数 [wpgen]，由 let-绑定所绑定的变量在遍历该 let-绑定构造时会被替换。
    因此，若 [wpgen] 遇到了自由变量，就说明该变量原本是一个悬空的自由变量，
    从而初始源项是无效的。

    不过，尽管对于 [triple (trm_var x) H Q] 和 [H ==> wp (trm_var x) Q] 都没有
    推理规则，我们仍需为 [wpgen (trm_var x) Q] 提供某个有意义的定义，以反映此情况
    绝不应发生。堆谓词 [\[False]] 恰当地表达了这一意图。

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_var x => \[False]
      ...
*)

(** 注：使用 \[False] 体现了这样一个事实：技术上我们完全可以以 [False] 作为前置条件，
    为自由变量陈述一条分离逻辑规则。该规则有三种表述方式： *)

Lemma wp_var : forall x Q,
  \[False] ==> wp (trm_var x) Q.
Proof using. intros. intros h Hh. destruct (hpure_inv Hh). false. Qed.

Lemma triple_var : forall x H Q,
  False ->
  triple (trm_var x) H Q.
Proof using. intros. false. Qed.

Lemma triple_var' : forall x Q,
  triple (trm_var x) \[False] Q.
Proof using. intros. rewrite <- wp_equiv. applys wp_var. Qed.

(** 这些规则全都是正确的，只是毫无用处。 *)

(* ----------------------------------------------------------------- *)
(** *** 函数应用的 [wpgen] 定义 *)

(** 考虑处于【A-正规形式|A-Normal Form】的应用，即形如 [trm_app v1 v2] 的应用。
    我们此前见过针对已知函数应用的 [wp] 风格规则，例如 [trm_app (val_fun x t1) v2]。
    然而，函数 [v1] 通常是通过 [triple] 来给出规约的。（若 [v1] 是原始函数，或来自
    函数实参，则 [v1] 甚至可能不具有 [val_fun x t1] 的形状。）

    因此，我们希望通过展示形如 [triple (trm_app v1 v2) H Q] 的三元组来对应用
    [trm_app v1 v2] 进行推理。如本章前面所建议的，[wpgen (trm_app t1 t2) Q]
    的定义应对应于某个使 [triple (trm_app v1 v2) H Q] 成立的堆谓词 [H]。 *)

(** 将这一直觉形式化的公式为：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_app t1 t2 => exists H, H \* \[triple t H Q]
      ...
*)

(** 另一种做法是将 [wpgen (trm_app t1 t2) Q] 定义为 [wp (trm_app t1 t2) Q]。
    换言之，对函数应用定义 [wpgen] 时，可以回退到 [wp] 的语义定义：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_app t1 t2 => wp t Q
      ...

    不过，这种定义每次都需要将 [wp] 转换为 [triple]，因为按照惯例，规约是用谓词
    [triple] 表达的。 *)

(** 注：本课程始终假设项均以 A-正规形式书写。尽管如此，我们仍需为非 A-正规形式的项
    定义 [wpgen]。一种做法是将所有这类项映射到 [\[False]]。但是，即便对于
    [trm_app t1 t2] 中 [t1] 和 [t2] 不全是值的情况，将 [wpgen (trm_app t1 t2)]
    定义为 [wp (trm_app t1 t2)] 依然是正确的。因此，在 [wpgen] 的定义中不必费心
    检查 [trm_app] 的实参是否确实为值。 *)

(* ----------------------------------------------------------------- *)
(** *** 条件语句的 [wpgen] 定义 *)

(** 最后考虑 if 语句。回顾使用 Rocq 条件表达式陈述的 [wp] 风格推理规则。 *)

Parameter wp_if : forall (b:bool) t1 t2 Q,
  (if b then (wp t1 Q) else (wp t2 Q)) ==> wp (trm_if (val_bool b) t1 t2) Q.

(** 源程序中通常会出现条件语句 [trm_if (trm_var x) t1 t2]，对 [x] 执行替换后会变为
    [trm_if (trm_val v) t1 t2]，其中 [v] 是类型为 [val] 的抽象值。然而，由于我们
    处理的是可能非良型的程序，一般而言并不能保证该值是布尔值。因此，我们需要为所有形如
    [trm_if (trm_val v0) t1 t2] 的 if 语句定义 [wpgen]，其中 [v0] 的形状未知。

    然而，上述推理规则 [wp_if] 的右侧形式为 [wp (trm_if (val_bool b) t1 t2) Q]，
    它仅在 [trm_if] 的第一个实参在语法上是布尔值 [b] 时才适用。为消除这一不匹配，
    项 [trm_if t0 t1 t2] 的 [wpgen] 定义对布尔值 [b] 进行存在量化，并要求
    [t0 = trm_val (val_bool b)]。如此一来，若 [t0] 不是布尔值，则
    [wpgen (trm_if t0 t1 t2) Q] 等价于 [\[False]]；若 [t0] 形如 [val_bool b]，
    则可对 [b] 进行分类讨论，依据 [b] 的值在 [wpgen t1 Q] 与 [wpgen t2 Q] 之间切换。 *)

(** 形式化定义如下：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      ...
      | trm_if t0 t1 t2 =>
          \exists (b:bool), \[t0 = trm_val (val_bool b)]
            \* (if b then (wpgen t1) Q else (wpgen t2) Q)
      ...
*)

(* ----------------------------------------------------------------- *)
(** *** 目前为止的定义总结 *)

(** 综上所述，我们定义了：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      | trm_val v => Q v
      | trm_fun x t1 => Q (val_fun x t)
      | trm_fix f x t1 => Q (val_fix f x t)
      | trm_seq t1 t2 => wpgen t1 (fun v => wpgen t2 Q)
      | trm_let x t1 t2 => wpgen t1 (fun v => wpgen (subst x v t2) Q)
      | trm_var x => \[False]
      | trm_app t1 t2 => exists H, H \* \[triple t H Q]
      | trm_if t0 t1 t2 =>
          \exists (b:bool), \[t0 = trm_val (val_bool b)]
            \* (if b then (wpgen t1) Q else (wpgen t2) Q)
      end.

    如前所述，由于递归调用 [wpgen (subst x v t2) Q] 的存在，此定义并非结构上递归，
    因此不会被 Rocq 接受。下一步我们将解决此问题。 *)

(* ================================================================= *)
(** ** 用 [wpgen] 进行计算 *)

(** 为使 [wpgen] 在结构上递归，思路是将替换推迟到递归的叶子处执行。为此，我们引入
    替换语境 [E] 来记录待执行的替换。具体而言，我们将函数修改为 [wpgen E t] 的形式，
    其中 [E] 表示从变量到值的绑定列表。其意图是让 [wpgen E t] 计算项 [isubst E t]
    的最弱前置条件，其中 [isubst E t] 表示将 [E] 中所有绑定替换入项 [t] 所得的结果。 *)

(* ----------------------------------------------------------------- *)
(** *** 语境 *)

(** 语境 [E] 表示为将变量关联到值的关联列表。回顾所有值都是闭合的，即不含自由变量。 *)

Definition ctx : Type := list (var * val).

(** 「【迭代替换|Iterated Substitution】」操作记作 [isubst E t]，用于描述将语境 [E]
    中【所有】绑定替换入项 [t] 的过程。 *)

(** 其实现方式很标准：函数递归遍历项，并在到达变量时在语境 [E] 中查找。该操作需要注意
    遵守【变量遮蔽|Variable Shadowing】规则。为此，在遍历变量 [x] 的绑定器时，
    会移除 [E] 中原先可能存在的所有 [x] 的条目。

    [isubst] 的形式化定义涉及关联列表上的两个辅助函数：查找与移除。关联列表上的查找操作
    [lookup x E] 定义很标准，它返回一个值的 option。 *)

Fixpoint lookup (x:var) (E:ctx) : option val :=
  match E with
  | nil => None
  | (y,v)::E1 => if var_eq x y
                   then Some v
                   else lookup x E1
  end.

(** 移除操作记作 [rem x E]，其定义也很标准，返回过滤后的语境。 *)

Fixpoint rem (x:var) (E:ctx) : ctx :=
  match E with
  | nil => nil
  | (y,v)::E1 =>
      let E1' := rem x E1 in
      if var_eq x y then E1' else (y,v)::E1'
  end.

(** 于是，操作 [isubst E t] 可以定义为项 [t] 上的递归函数：到达变量 [x] 时调用
    [lookup x E]，遍历名称为 [x] 的绑定时调用 [rem x E]。 *)

Fixpoint isubst (E:ctx) (t:trm) : trm :=
  match t with
  | trm_val v =>
       v
  | trm_var x =>
       match lookup x E with
       | None => t
       | Some v => v
       end
  | trm_fun x t1 =>
       trm_fun x (isubst (rem x E) t1)
  | trm_fix f x t1 =>
       trm_fix f x (isubst (rem x (rem f E)) t1)
  | trm_app t1 t2 =>
       trm_app (isubst E t1) (isubst E t2)
  | trm_seq t1 t2 =>
       trm_seq (isubst E t1) (isubst E t2)
  | trm_let x t1 t2 =>
       trm_let x (isubst E t1) (isubst (rem x E) t2)
  | trm_if t0 t1 t2 =>
       trm_if (isubst E t0) (isubst E t1) (isubst E t2)
  end.

(** 注：也可以通过在 [E] 的绑定列表上迭代一元替换 [subst] 来定义替换。不过，
    这种替代方案得到的函数效率较低，且会导致更复杂的证明。 *)

(** 下面我们逐一展示重构后的 [wpgen E t] 定义。阅读这些定义时，请记住 [wpgen E t]
    被解释为 [isubst E t] 的最弱前置条件。 *)

(* ----------------------------------------------------------------- *)
(** *** Let-绑定的情况 *)

(** 当函数 [wpgen] 遍历 let-绑定时，它不立即执行替换，而是简单地扩展当前语境。
    具体而言，调用 [wpgen E (trm_let x t1 t2)] 会触发对 [wpgen ((x,v)::E) t2]
    的递归调用。对应的定义如下：

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct (match t with
        ...
        | trm_let x t1 t2 => fun Q =>
             (wpgen E t1) (fun v => wpgen ((x,v)::E) t2)
        ...
        ) end.
*)

(* ----------------------------------------------------------------- *)
(** *** 变量的情况 *)

(** 当 [wpgen] 到达变量时，它在语境 [E] 中查找变量 [x] 的绑定。具体而言，求值
    [wpgen E (trm_var x)] 会触发对 [lookup x E] 的调用。若语境 [E] 将变量 [x]
    绑定到某个值 [v]，则 [lookup x E] 返回 [Some v]，此时 [wpgen] 返回值 [v]
    的最弱前置条件，即 [Q v]。反之，若 [E] 未绑定 [x]，查找操作返回 [None]，此时
    [wpgen] 返回 [\[False]]，即卡住程序的最弱前置条件。

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct (match t with
        ...
        | trm_var x => fun Q =>
             match lookup x E with
             | Some v => Q v
             | None => \[False]
             end
        ...
        ) end.
*)

(* ----------------------------------------------------------------- *)
(** *** 应用的情况 *)

(** 回顾不带替换语境的 [wpgen] 定义：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
       match t with
       ..
       | trm_app t1 t2 => fun Q => exists H, H \* \[triple t H Q]
*)

(** 在带语境的定义中，[triple t H Q] 中出现的项 [t] 需要替换为 [isubst E t]。

    Fixpoint wpgen (t:trm) : formula :=
      mkstruct (match t with
        ...
        | trm_app v1 v2 => fun Q => exists H, H \* \[triple (isubst E t) H Q]
        ..
*)

(* ----------------------------------------------------------------- *)
(** *** 函数定义的情况 *)

(** 设 [t] 为函数定义，例如 [trm_fun x t1]。这里同样将公式 [wpgen E t] 解释为
    [isubst E t] 的最弱前置条件。

    在 [t] 为 [trm_fun x t1] 时展开 [isubst] 的定义，可得
    [trm_fun x (isubst (rem x E) t1)]。

    对应的值为 [trm_val x (isubst (rem x E) t1)]，该值的最弱前置条件为
    [fun Q => Q (val_fun x (isubst (rem x E) t1))]。

    因此，[wpgen E t] 按如下方式处理函数（以及递归函数）： *)

(**
    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct (match t with
        ...
        | trm_fun x t1 => fun Q => Q (val_fun x (isubst (rem x E) t1))
        | trm_fix f x t1 => fun Q => Q (val_fix f x (isubst (rem x (rem f E)) t1))
        ...
        ) end.
*)

(* ----------------------------------------------------------------- *)
(** *** [wpgen]：终于得到可执行的函数 *)

Module WpgenExec1.

(** 终于，我们得到了一个能通过 Rocq 类型检查、并可用于有效计算分离逻辑中
    最弱前置条件的 [wpgen] 定义。 *)

Fixpoint wpgen (E:ctx) (t:trm) (Q:val->hprop) : hprop :=
  match t with
  | trm_val v => Q v
  | trm_fun x t1 => Q (val_fun x (isubst (rem x E) t1))
  | trm_fix f x t1 => Q (val_fix f x (isubst (rem x (rem f E)) t1))
  | trm_seq t1 t2 => wpgen E t1 (fun v => wpgen E t2 Q)
  | trm_let x t1 t2 => wpgen E t1 (fun v => wpgen ((x,v)::E) t2 Q)
  | trm_var x =>
       match lookup x E with
       | Some v => Q v
       | None => \[False]
       end
  | trm_app v1 v2 => \exists H, H \* \[triple (isubst E t) H Q]
  | trm_if t0 t1 t2 =>
      \exists (b:bool), \[t0 = trm_val (val_bool b)]
        \* (if b then (wpgen E t1) Q else (wpgen E t2) Q)
  end.

(** 下一章我们将证明 [wpgen] 的可靠性。此刻，我们仅先陈述可靠性定理，随后说明如何
    利用它来验证具体程序。 *)

Parameter wpgen_sound : forall E t Q,
   wpgen E t Q ==> wp (isubst E t) Q.

(** 上述蕴含式特别表明，我们可以通过证明 [H ==> wpgen t Q] 来推导出 [triple t H Q]。
    一个有用的推论将此可靠性定理与规则 [triple_app_fun] 相结合，从而能够确立函数的
    三元组。

    回顾 [Rules] 一章中的 [triple_app_fun]。 *)

Parameter triple_app_fun : forall x v1 v2 t1 H Q,
  v1 = val_fun x t1 ->
  triple (subst x v2 t1) H Q ->
  triple (trm_app v1 v2) H Q.

(** 将上述规则改写为针对 [wpgen] 的规则需要 3 步。

    第一步，用 [wp] 改写前提 [triple (subst x v2 t1) H Q]，得到
    [H ==> wp (subst x v2 t1) Q]。

    第二步，注意到项 [subst x v2 t1] 等于 [isubst ((x,v2)::nil) t1]（该等式由下一章
    证明的引理 [subst_eq_isubst_one] 刻画）。因此，堆谓词 [wp (subst x v2 t1) Q]
    等价于 [wp (isubst ((x,v2)::nil) t1)]。

    第三步，根据 [wpgen_sound]，[wp (isubst ((x,v2)::nil) t1)] 被
    [wpgen ((x,v2)::nil) t1] 所蕴含。因此可以用后者替代前者作为前提。由此便得到以下
    引理，它正是策略 [xwp] 实现的核心。 *)

Parameter triple_app_fun_from_wpgen : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.

(* ----------------------------------------------------------------- *)
(** *** 在具体程序上执行 [wpgen] *)

Import ExamplePrograms.

(** 让我们利用 [triple_app_fun_from_wpgen] 来演示 [wpgen] 在实际程序上的计算。
    回顾（定义于 Rules 中的）函数 [incr] 及其如下规约。 *)

Lemma triple_incr : forall (p:loc) (n:int),
  triple (trm_app incr p)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).
Proof using.
  intros. applys triple_app_fun_from_wpgen. { reflexivity. }
  simpl. (* 在此处查看目标…… *)
Abort.

(** 在上述证明片段的末尾，目标形如 [H ==> F Q]，其中 [H] 表示前置条件，[Q] 表示
    后置条件，而 [F] 是描述函数 [incr] 函数体的公式。在这个公式中，读者可以看到
    所涉及原始操作的三元组。不过可以看到，该目标依然难以与原始程序建立直观对应。
    接下来，我们将说明如何配置 [wpgen]，使其输出清晰可读、并与原始源代码相似。 *)

(* ----------------------------------------------------------------- *)
(** *** [wpgen] 的后果与框架性质 *)

(** **** 练习： 3 stars，标准，特别有用 (wpgen_conseq)

    证明 [wpgen E t] 满足与 [wp t] 相同的后果规则。该命题直接改编自 [WPsem]
    中的 [wp_conseq]。提示：以 [intros t. induction t.] 开始证明。 *)

Lemma wpgen_conseq : forall t E Q1 Q2,
  Q1 ===> Q2 ->
  wpgen E t Q1 ==> wpgen E t Q2.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 4 stars，标准，特别有用 (wpgen_frame)

    证明 [wpgen E t] 满足与 [wp t] 相同的框架规则。该命题直接改编自 [WPsem]
    中的 [wp_frame]。序列的情况不太容易。 *)

Lemma wpgen_frame : forall t E H Q,
  (wpgen E t Q) \* H ==> wpgen E t (Q \*+ H).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End WpgenExec1.

(* ================================================================= *)
(** ** 优化 [wpgen] 输出的可读性 *)

(** 为提升 [wpgen] 所生成公式的可读性，我们采取以下 3 个步骤：

    - 首先，修改 [wpgen] 的写法，使 [fun (Q:val->hprop) =>] 出现在
      [match t with] 的各分支内部，而非包围在外部；
    - 其次，为 [match t with] 的每个分支引入一个辅助定义；
    - 最后，为每个辅助定义引入相应的记法。 *)

(* ----------------------------------------------------------------- *)
(** *** 可读性第 1 步：将函数移至分支下方 *)

(** 我们将 [fun Q] 分配到 [match t] 的各分支内部。具体而言，将：

 Fixpoint wpgen (E:ctx) (t:trm) (Q:val->hprop) : hprop :=
   match t with
   | trm_val v     =>  Q v
   | trm_fun x t1  =>  Q (val_fun x (isubst (rem x E) t1))
   ...
   end.

    改写为等价形式：

 Fixpoint wpgen (E:ctx) (t:trm) : (val->hprop)->hprop :=
   match t with
   | trm_val v     =>  fun (Q:val->hprop) => Q v
   | trm_fun x t1  =>  fun (Q:val->hprop) => Q (val_fun x (isubst (rem x E) t1))
   ...
   end.
*)

(** [wpgen E t] 的结果类型是 [(val->hprop)->hprop]。此后我们用 [formula] 作为
    该类型的简写。这一简写能提升可读性，尤其是在定义类型为 [formula->formula] 的
    组合子 [mkstruct] 时。 *)

Definition formula : Type := (val->hprop)->hprop.

(* ----------------------------------------------------------------- *)
(** *** 序列情况的可读性第 2 步与第 3 步 *)

(** 接下来我们引入辅助定义，用于表示 [match t] 构造每个分支的结果。具体而言，将

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      match t with
      ...
      | trm_seq t1 t2 =>  fun Q => (wpgen E t1) (fun v => wpgen E t2 Q)
      ...
      end.

    改写为等价形式：

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      match t with
      ...
      | trm_seq t1 t2 =>  wpgen_seq (wpgen E t1) (wpgen E t2)
      ...
     end.

    其中 [wpgen_seq] 定义如下。 *)

Definition wpgen_seq (F1 F2:formula) : formula := fun Q =>
  F1 (fun v => F2 Q).

(** 此处 [F1] 和 [F2] 分别表示递归调用 [wpgen E t1] 和 [wpgen E t2] 的结果。

    有了上述定义，[wgpen E (trm_seq t1 t2)] 会求值为
    [wp_seq (wpgen E t1) (wpgen E t2)]。 *)

(** 最后，我们为每种情况引入记法。对于序列，我们设置如下记法，使任何形如
    [wpgen_seq F1 F2] 的公式显示为 [Seq F1 ; F2 ]。 *)

Notation "'Seq' F1 ; F2" :=
  ((wpgen_seq F1 F2))
  (at level 68, right associativity,
   format "'[v' 'Seq'  '[' F1 ']'  ';'  '/'  '[' F2 ']' ']'").

(** 凭借这一记法，序列 [t1 ; t2] 的 [wpgen] 会显示为 [Seq F1 ; F2]，其中 [F1]
    和 [F2] 分别表示 [t1] 和 [t2] 的 [wpgen]。记法定义中的「format」子句仅用于改进
    公式的【美化打印|Pretty-Printing】。其中 ['/'] 的语义是建议换行，方括号用于界定
    排版块，前导方括号旁的字符「v」建议将各块垂直对齐，而 format 子句中的双空格表示
    需要打印一个空格（而非不留空隙）。 *)

(* ----------------------------------------------------------------- *)
(** *** 可读性第 2 步：其他构造的辅助定义 *)

(** 我们将上面针对序列展示的方法推广到其他所有项构造…… *)

Definition wpgen_val (v:val) : formula := fun Q =>
  Q v.

Definition wpgen_let (F1:formula) (F2of:val->formula) : formula := fun Q =>
  F1 (fun v => F2of v Q).

Definition wpgen_if (t:trm) (F1 F2:formula) : formula := fun Q =>
  \exists (b:bool), \[t = trm_val (val_bool b)] \* (if b then F1 Q else F2 Q).

Definition wpgen_fail : formula := fun Q =>
  \[False].

Definition wpgen_var (E:ctx) (x:var) : formula :=
  match lookup x E with
  | None => wpgen_fail
  | Some v => wpgen_val v
  end.

Definition wpgen_app (t:trm) : formula := fun Q =>
  \exists H, H \* \[triple t H Q].

(** [wpgen] 的新定义如下： *)

Module WpgenExec2.

Fixpoint wpgen (E:ctx) (t:trm) : formula :=
  match t with
  | trm_val v => wpgen_val v
  | trm_var x => wpgen_var E x
  | trm_fun x t1 => wpgen_val (val_fun x (isubst (rem x E) t1))
  | trm_fix f x t1 => wpgen_val (val_fix f x (isubst (rem x (rem f E)) t1))
  | trm_app t1 t2 => wpgen_app (isubst E t)
  | trm_seq t1 t2 => wpgen_seq (wpgen E t1) (wpgen E t2)
  | trm_let x t1 t2 => wpgen_let (wpgen E t1) (fun v => wpgen ((x,v)::E) t2)
  | trm_if t0 t1 t2 => wpgen_if (isubst E t0) (wpgen E t1) (wpgen E t2)
  end.

End WpgenExec2.

(* ----------------------------------------------------------------- *)
(** *** 可读性第 3 步：辅助定义的记法 *)

(** 我们将为序列引入的记法推广到其他所有项构造。对应记法定义如下。为避免与 TLC 中
    经典条件表达式的记法冲突，我们使用 [If_] 代替 [If]。 *)

Declare Scope wpgen_scope.

Notation "'Val' v" :=
  ((wpgen_val v))
  (at level 69) : wpgen_scope.

Notation "'Let' x ':=' F1 'in' F2" :=
  ((wpgen_let F1 (fun x => F2)))
  (at level 69, x name, right associativity,
  format "'[v' '[' 'Let'  x  ':='  F1  'in' ']'  '/'  '[' F2 ']' ']'")
  : wpgen_scope.

Notation "'If_' b 'Then' F1 'Else' F2" :=
  ((wpgen_if b F1 F2))
  (at level 69) : wpgen_scope.

Notation "'Fail'" :=
  ((wpgen_fail))
  (at level 69) : wpgen_scope.

(** 此外，当 [t] 表示函数应用时，我们为 [wpgen t] 的结果引入便捷记法。（这里仅覆盖
    一元和二元函数；文件 [LibSepReference.v] 提供了元数通用的定义。） *)

Notation "'App' f v1 " :=
  ((wpgen_app (trm_app f v1)))
  (at level 68, f, v1 at level 0) : wpgen_scope.

Notation "'App' f v1 v2 " :=
  ((wpgen_app (trm_app (trm_app f v1) v2)))
  (at level 68, f, v1, v2 at level 0) : wpgen_scope.

(* ----------------------------------------------------------------- *)
(** *** 带记法的 [wpgen] 演示 *)

Module WPgenWithNotation.
Import ExamplePrograms WpgenExec2.
Open Scope wpgen_scope.

(** 这里我们再次暂时公理化可靠性结果，以便观察如何在实践中利用该结果。 *)

Parameter triple_app_fun_from_wpgen : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.

(** 再次考虑 [incr] 的例子。 *)

Lemma triple_incr : forall (p:loc) (n:int),
  triple (trm_app incr p)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).
Proof using.
  intros. applys triple_app_fun_from_wpgen. { reflexivity. }
  simpl. (* 在此处查看目标……其形式为 [H ==> F Q]，
            其中 [F] 看起来很像 [incr] 函数体的代码。 *)
Abort.

(** 忽略空白符、alpha-重命名、多余括号以及 [Let] 和 [If] 后的引号，公式 [F] 读作：

      Let n := App val_get p in
      Let m := App (val_add n) 1 in
      App (val_set p) m
*)

(** 通过为 [wpgen] 引入中间定义，并为每个项构造引入关联记法，我们实现了这样的效果：
    对任意输入项 [t]，[wpgen] 的输出都是可读性良好的公式，其显示结果与 [t] 的
    源代码非常接近。 *)

End WPgenWithNotation.

(* ================================================================= *)
(** ** 扩展 [wpgen] 以处理结构规则 *)

(** 到目前为止提出的 [wpgen] 定义已经整合了各项构造的推理规则。前面证明的引理
    [wpgen_conseq] 与 [wpgen_frame] 也表明 [wpgen] 支持该逻辑的结构规则。然而，
    在验证具体程序 [t] 的中途，表达式 [wpgen nil t] 已经被化简展开，难以直接利用
    [wpgen_conseq] 和 [wpgen_frame] 引理。

    为了在验证具体程序时方便地应用这些规则，我们对 [wpgen] 的定义进行微调，使得即使在
    化简之后，它仍显然满足后果规则和框架规则。 *)

(* ----------------------------------------------------------------- *)
(** *** 在 [wpgen] 的定义中引入 [mkstruct] *)

(** 这一微调是在 [wpgen] 递归的每一步都引入一个名为 [mkstruct] 的特殊谓词，以刻画
    应用结构规则的可能性。

    Fixpoint wpgen (E:ctx) (t:trm) : (val->hprop)->hprop :=
      mkstruct (
        match t with
        | trm_val v => wpgen_val v
        ...
        end).

  按此定义，[wpgen E t] 的任意输出必然形如 [mkstruct F]，其中 [F] 是描述 [t] 的
  最弱前置条件的公式。

  下一步是探究 [mkstruct] 应当满足哪些性质。 *)

(* ----------------------------------------------------------------- *)
(** *** [mkstruct] 的性质 *)

Module MkstructProp.

(** 由于 [mkstruct] 出现在 [wpgen] 函数体的原型与 [match] 之间，其类型必须是
    [formula->formula]。 *)

Parameter mkstruct : formula->formula.

(** 其次，[mkstruct] 应当满足模仿最弱前置条件风格框架规则与后果规则
    （[wp_frame] 和 [wp_conseq]）的推理规则。 *)

Parameter mkstruct_frame : forall (F:formula) H Q,
  (mkstruct F Q) \* H ==> mkstruct F (Q \*+ H).

Parameter mkstruct_conseq : forall (F:formula) Q1 Q2,
  Q1 ===> Q2 ->
  mkstruct F Q1 ==> mkstruct F Q2.

(** 此外，当不需要应用框架规则或后果规则时，操作 [wpgen] 生成公式的用户应当能够从
    输出头部去除谓词 [mkstruct]。这种【擦除性质|Erasure Property】由以下蕴含式刻画。 *)

Parameter mkstruct_erase : forall (F:formula) Q,
  F Q ==> mkstruct F Q.

(** 更进一步，为了完成 [wpgen] 的可靠性证明，谓词 [mkstruct] 必须是【协变|Covariant】
    的：若 [F1] 蕴含 [F2]，则 [mkstruct F1] 也应蕴含 [mkstruct F2]。 *)

Parameter mkstruct_monotone : forall F1 F2 Q,
  (forall Q, F1 Q ==> F2 Q) ->
  mkstruct F1 Q ==> mkstruct F2 Q.

End MkstructProp.

(* ----------------------------------------------------------------- *)
(** *** [mkstruct] 的实现 *)

(** 好消息是，确实存在满足 [mkstruct] 全部四条所需性质的谓词。其定义乍看之下可能
    宛如魔法，事实上也无需深入理解该定义或随后的证明。唯一关键的事实在于：存在满足
    所需性质的谓词 [mkstruct]。 *)

Definition mkstruct (F:formula) : formula :=
  fun Q => \exists Q1, F Q1 \* (Q1 \--* Q).

(** 这里的【魔杖|Magic Wand】乍看可能令人困惑，但上述定义令人联想起 [wp_ramified]，
    后者一次性刻画了分离逻辑中所有结构推理规则的表达能力。展开魔杖的定义后便能更清楚地
    看到：[mkstruct F] 描述的是一类程序，它在当前状态下执行产生后置条件 [Q]，当且仅当
    公式 [F] 描述的程序在当前状态的某个子集上执行产生后置条件 [Q1]，且将当前状态的
    其余部分（即由 [H] 描述的部分）添加到后置条件 [Q1] 上后，对应于后置条件 [Q]。 *)

Definition mkstruct' (F:formula) : formula :=
  fun (Q:val->hprop) => \exists Q1 H, F Q1 \* H \* \[Q1 \*+ H ===> Q].

(** [mkstruct] 的四条性质都可以轻松验证。 *)

Lemma mkstruct_frame : forall F H Q,
  (mkstruct F Q) \* H ==> mkstruct F (Q \*+ H).
Proof using. intros. unfold mkstruct. xpull. intros Q'. xsimpl*. Qed.

Lemma mkstruct_conseq : forall F Q1 Q2,
  Q1 ===> Q2 ->
  mkstruct F Q1 ==> mkstruct F Q2.
Proof using. introv WQ. unfold mkstruct. xpull. intros Q'. xsimpl*. Qed.

Lemma mkstruct_erase : forall F Q,
  F Q ==> mkstruct F Q.
Proof using. intros. unfold mkstruct. xsimpl. Qed.

Lemma mkstruct_monotone : forall F1 F2 Q,
  (forall Q, F1 Q ==> F2 Q) ->
  mkstruct F1 Q ==> mkstruct F2 Q.
Proof using. introv WF. unfolds mkstruct. xpull. intros Q'. xchanges WF. Qed.

(* ----------------------------------------------------------------- *)
(** *** 带 [mkstruct] 的 [wpgen] 定义 *)

(** [wpgen] 的最终定义在先前定义的基础上，在 [match t with] 构造之前插入了谓词
    [mkstruct]。 *)

Fixpoint wpgen (E:ctx) (t:trm) : formula :=
  mkstruct (match t with
  | trm_val v => wpgen_val v
  | trm_var x => wpgen_var E x
  | trm_fun x t1 => wpgen_val (val_fun x (isubst (rem x E) t1))
  | trm_fix f x t1 => wpgen_val (val_fix f x (isubst (rem x (rem f E)) t1))
  | trm_app t1 t2 => wpgen_app (isubst E t)
  | trm_seq t1 t2 => wpgen_seq (wpgen E t1) (wpgen E t2)
  | trm_let x t1 t2 => wpgen_let (wpgen E t1) (fun v => wpgen ((x,v)::E) t2)
  | trm_if t0 t1 t2 => wpgen_if (isubst E t0) (wpgen E t1) (wpgen E t2)
  end).

(** 为避免阅读 [wpgen] 输出时过于杂乱，我们为 [mkstruct F] 引入轻量简写，
    使其简单地显示为 [`F]。 *)

Notation "` F" := (mkstruct F) (at level 10, format "` F") : wpgen_scope.

(** 我们再次暂时公理化可靠性结果，以便展示它在实践中如何运用。 *)

Parameter triple_app_fun_from_wpgen : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.

(* ================================================================= *)
(** ** X-策略的实现 *)

(* ----------------------------------------------------------------- *)
(** *** 用于实现 X-策略的 X-引理 *)

(** 搭建验证框架的最后一个主要步骤，是引入辅助处理 [wpgen] 所生成公式的引理与策略。
    对于每个项构造以及 [mkstruct]，我们都引入一条专用引理，称为「x...-引理」，
    用于协助消去该构造。 *)

(** [xstruct_lemma] 是 [mkstruct_erase] 的另一种表述。 *)

Lemma xstruct_lemma : forall F H Q,
  H ==> F Q ->
  H ==> mkstruct F Q.
Proof using. introv M. xchange M. applys mkstruct_erase. Qed.

(** [xval_lemma] 重新表述了 [wpgen_val] 的定义，只需展开定义即可证明。 *)

Lemma xval_lemma : forall v H Q,
  H ==> Q v ->
  H ==> wpgen_val v Q.
Proof using. introv M. applys M. Qed.

(** [xlet_lemma] 重新表述了 [wpgen_let] 的定义，只需展开定义即可证明。 *)

Lemma xlet_lemma : forall H F1 F2of Q,
  H ==> F1 (fun v => F2of v Q) ->
  H ==> wpgen_let F1 F2of Q.
Proof using. introv M. xchange M. Qed.

(** 同理，[xseq_lemma] 重新表述了 [wpgen_seq]。 *)

Lemma xseq_lemma : forall H F1 F2 Q,
  H ==> F1 (fun v => F2 Q) ->
  H ==> wpgen_seq F1 F2 Q.
Proof using. introv M. xchange M. Qed.

(** [xapp_lemma] 适用于 [wpgen] 在函数应用上生成的目标。此类情况下，证明义务形如
    [H ==> (wpgen_app t) Q]。[xapp_lemma] 重新表述了框架-后果规则，使得我们可以
    利用函数的规约三元组来对该函数的调用进行推理。 *)

Lemma xapp_lemma : forall t Q1 H1 H2 H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  H ==> wpgen_app t Q.
Proof using.
  introv M WH WQ. unfold wpgen_app. xsimpl. applys* triple_conseq_frame M.
Qed.

(** [xwp_lemma] 是 [triple_app_fun_from_wpgen] 的别名，用于确立函数应用的三元组。 *)

Lemma xwp_lemma : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.
Proof using. introv M1 M2. applys* triple_app_fun_from_wpgen. Qed.

(* ----------------------------------------------------------------- *)
(** *** 使用 X-引理的证明示例 *)

(** 让我们演示「x-引理」如何使验证证明脚本更加清晰。 *)

Module ProofsWithXlemmas.
Import ExamplePrograms.
Open Scope wpgen_scope.

Lemma triple_incr : forall (p:loc) (n:int),
  triple (trm_app incr p)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).
Proof using.
  intros.
  applys xwp_lemma. { reflexivity. }
  (* 在此处 [wpgen] 函数执行计算。 *)
  simpl.
  (* 注意每个节点都以 [mkstruct] 开头。
     注意程序变量已被全部消除。 *)
  applys xstruct_lemma.
  applys xlet_lemma.
  applys xstruct_lemma.
  applys xapp_lemma. { apply triple_get. } { xsimpl. }
  xpull; intros ? ->.
  applys xstruct_lemma.
  applys xlet_lemma.
  applys xstruct_lemma.
  applys xapp_lemma. { apply triple_add. } { xsimpl. }
  xpull; intros ? ->.
  applys xstruct_lemma.
  applys xapp_lemma. { apply triple_set. } { xsimpl. }
  xsimpl.
Qed.

(** **** 练习： 2 stars，标准，特别有用 (triple_succ_using_incr_with_xlemmas)

    使用 x-引理，简化 [triple_succ_using_incr] 的证明（此前在 [Rules] 一章中
    曾直接使用三元组完成该证明）。 *)

Lemma triple_succ_using_incr_with_xlemmas : forall (n:int),
  triple (trm_app succ_using_incr n)
    \[]
    (fun v => \[v = n+1]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End ProofsWithXlemmas.


(* ----------------------------------------------------------------- *)
(** *** X-策略的定义 *)

(** 接下来，我们为每条 x-引理引入一个专用策略，以应用该引理并处理相关的繁琐步骤。
    [xstruct] 消去形如 [H ==> mkstruct F Q] 的目标中前导的 [mkstruct]。 *)

Tactic Notation "xstruct" :=
  applys xstruct_lemma.

(** 策略 [xval]、[xseq] 与 [xlet] 会先在存在前导 [mkstruct] 时调用 [xstruct]，
    再应用对应的 x-引理。 *)

Tactic Notation "xstruct_if_needed" :=
  try match goal with |- ?H ==> mkstruct ?F ?Q => xstruct end.

Tactic Notation "xval" :=
  xstruct_if_needed; applys xval_lemma.

Tactic Notation "xlet" :=
  xstruct_if_needed; applys xlet_lemma.

Tactic Notation "xseq" :=
  xstruct_if_needed; applys xseq_lemma.

(** [xapp_nosubst] 在适用时先调用 [xseq] 或 [xlet]，再应用 [xapp_lemma]。
    稍后我们将把 [xapp] 定义为 [xapp_nosubst] 的增强版，使其能够自动执行替换。 *)

Tactic Notation "xseq_xlet_if_needed" :=
  try match goal with |- ?H ==> mkstruct ?F ?Q =>
  match F with
  | wpgen_seq ?F1 ?F2 => xseq
  | wpgen_let ?F1 ?F2of => xlet
  end end.

Tactic Notation "xapp_nosubst" constr(E) :=
  xseq_xlet_if_needed; xstruct_if_needed;
  applys xapp_lemma E; [ xsimpl | xpull ].

(** [xwp] 应用 [xwp_lemma]，随后请求 Rocq 对 [wpgen] 函数求值。（出于技术原因，
    下面的定义需要显式请求展开 [wpgen_var]。） *)

Tactic Notation "xwp" :=
  intros; applys xwp_lemma;
  [ first [ reflexivity | eassumption ]
  | simpl; unfold wpgen_var; simpl ].

(** 现在让我们用 x-策略而非 x-引理重温之前的证明脚本。请读者体会简洁程度上的提升。 *)

Module ProofsWithXtactics.
Import ExamplePrograms.
Open Scope wpgen_scope.

Lemma triple_incr : forall (p:loc) (n:int),
  triple (trm_app incr p)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).
Proof using.
  xwp.
  xapp_nosubst triple_get. intros ? ->.
  xapp_nosubst triple_add. intros ? ->.
  xapp_nosubst triple_set.
  xsimpl.
Qed.

(** **** 练习： 2 stars，标准，特别有用 (triple_succ_using_incr_with_xtactics)

    使用 x-策略证明 [succ_using_incr]。 *)

Lemma triple_succ_using_incr_with_xtactics : forall (n:int),
  triple (trm_app succ_using_incr n)
    \[]
    (fun v => \[v = n+1]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End ProofsWithXtactics.

(* ----------------------------------------------------------------- *)
(** *** 改进 [xapp] 的后处理 *)

(** 上述证明频繁出现 [intros ? ->] 或 [intros ? x ->]（其中 [x] 为某个变量）的模式。
    每当代码中所调用函数的规约包含形如 [fun v => \[v = ..]] 或
    [fun v => \[v = ..] \* ..] 的后置条件时，通常就会出现这种模式。让我们设计一个
    名为 [xapp] 的策略来自动处理它。

    其实现中的模式会匹配调用 [xapp_nosubst] 后生成的目标形状，并尝试执行引入与替换。
    读者无需深究此 Ltac 定义的细节。 *)

Tactic Notation "xapp_try_subst" := (* 仅供内部使用 *)
  try match goal with
  | |- forall (r:val), (r = _) -> _ => intros ? ->
  | |- forall (r:val), forall x, (r = _) -> _ =>
      let y := fresh x in intros ? y ->; revert y
  end.

Tactic Notation "xapp" constr(E) :=
  xapp_nosubst E; xapp_try_subst.

(* ----------------------------------------------------------------- *)
(** *** 供 [xapp] 策略使用的规约引理数据库 *)

(** 显式地向 [xapp_nosubst] 或 [xapp] 传入参数十分繁琐。为省去这一麻烦，我们建立一个
    规约引理数据库，使 [xapp] 能够自动查找相关规约。实际的 CFML 工具使用专门的查找表，
    将函数名绑定到规约引理。但在本课程中，我们采用一种基于 [eauto] 标准提示的更简单机制。
    在此框架下，我们可以使用 [Hint Resolve ... : triple] 命令注册规约引理，如下所示。 *)

#[global] Hint Resolve triple_get triple_set triple_ref
                       triple_free triple_add : triple.

(** 无参变体 [xapp_subst] 与 [xapp] 通过调用 [eauto with triple] 来检索相关规约。

    利用 [triple] 数据库的 [xapp] 策略有一个不足：若规约包含 [eauto] 无法求解的
    前提，它就无法自动应用该规约。要使用此类规约，我们需要通过 [xapp E] 显式提供规约。
    该策略定义在 [LibSepReference.v] 中；由于其实现较为繁琐，此处不作详述。 *)

Tactic Notation "xapp_nosubst" :=
  xseq_xlet_if_needed; xstruct_if_needed;
  applys xapp_lemma; [ solve [ eauto with triple ] | xsimpl | xpull ].

Tactic Notation "xapp" :=
  xapp_nosubst; xapp_try_subst.

(* ----------------------------------------------------------------- *)
(** *** 使用 X-策略进行验证的演示 *)

Module ProofsWithAdvancedXtactics.
Import ExamplePrograms.
Open Scope wpgen_scope.

(** 前几节定义的策略可以用来像本课程前两章那样完成证明。例如，下面是自增函数的证明。 *)

Lemma triple_incr : forall (p:loc) (n:int),
  triple (trm_app incr p)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).
Proof using.
  xwp. xapp. xapp. xapp. xsimpl.
Qed.

#[global] Hint Resolve triple_incr : triple.

(** 综上所述，我们展示了如何利用 [wpgen]、x-引理与 x-策略，实现一个基于分离逻辑的
    实用验证框架的核心部分。 *)

End ProofsWithAdvancedXtactics.

(* ================================================================= *)
(** ** 对局部函数进行推理 *)

Module ExampleLocalFunWpgen.
Import DemoPrograms WpgenExec2.
Open Scope wpgen_scope.

(** 考虑以下程序：它定义了一个用于自增引用单元 [p] 的局部函数 [f]，然后两次调用
    [f()]。本例旨在说明如何对局部函数进行推理。

OCaml:

  fun p ->
    let f = (fun () -> incr p) in
    f();
    f()
*)

Definition incrtwice : val :=
  <{ fun 'p =>
       let 'f = (fun_ 'u => incr 'p) in
       'f ();
       'f () }>.

(** 对这段代码有两种可能的推理方法。

    第一种方法保留「[f] 的代码为 [fun () -> incr p]」这一假设，并在每次遇到对 [f]
    的调用时，于调用点「【内联|Inlining】」[f] 的代码。当 [f] 仅出现一次时，这种方法
    非常有效。然而，若 [f] 出现多次，用户就不得不对相同的代码模式反复推理多次。

    第二种方法能得到模块化的证明。在对 [f] 的定义进行推理时，我们断言并证明 [f] 的
    一条规约，随后立即丢弃所有暴露 [f] 具体代码的信息。此后，每当遇到对 [f] 的调用时，
    只需使用 [xapp] 来利用局部函数 [f] 的规约，就像我们一直对顶层函数调用所做的那样。

    下面我们将演示这两种方法，并顺带引入几个用于局部函数的附加 x-策略。 *)

(* ----------------------------------------------------------------- *)
(** *** 1. 通过内联对局部函数进行推理 *)

(** 首先，我们直接尝试使用 [xlet] 和 [xval] 策略对函数定义进行推理。 *)

Lemma triple_incrtwice_using_xval : forall (p:loc) (n:int),
  triple (incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp.
(** 此时，我们得到了函数 [incrtwice] 函数体的公式，它将值 [fun {"u"} => {incr p}]
    绑定到名称 [v]。 *)
  xlet.
(** 输入 [xlet] 后，焦点落在值 [fun {"u"} => {incr p}] 上。随后 [xval] 策略会将
    该值替换到公式的其余部分中。 *)
  xval.
(** 由于 [incrtwice] 的函数体包含两次对局部函数 [f] 的调用，所得公式包含两份
    [fun {"u"} => {incr p}] 的副本。一般而言，这种复制是有问题的，因为它会导致公式
    规模显著膨胀。 *)
Abort.

(** 因此，我们引入 [xlet] 策略的一个变体，名为 [xletval]，它通过在 Rocq 语境中引入
    等式来处理 let-绑定。例如，对于我们的局部函数 [f]，会引入一个类型为 [val] 的
    新假设 [f]，同时提供一条断言 [f] 等于 [fun {"u"} => {incr p}] 的假设来刻画值
    [f]。让我们先定义策略 [xletval]，再演示其用法。 *)

(** 策略 [xletval] 适用于源自形如 [let x = v1 in t2] 的项的公式。它通过在目标中引入
    对变量 [x] 以及假设 [x = v1] 的全称量化，来处理绑定 [let x = v1]。 *)

Lemma xletval_lemma : forall H v1 F2of Q,
  (forall x, x = v1 -> H ==> F2of x Q) ->
  H ==> wpgen_let (mkstruct (wpgen_val v1)) F2of Q.
Proof using.
  introv M. applys xlet_lemma. apply xstruct_lemma.
  apply xval_lemma. applys* M.
Qed.

Tactic Notation "xletval" :=
  xstruct_if_needed; applys xletval_lemma.

Lemma triple_incrtwice_using_xletval : forall (p:loc) (n:int),
  triple (incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp. xletval. intros f Hf.
(** 如前所述，使用 [xletval] 对局部函数定义推理会引入名称 [f] 以及类型为
    [f = <{ fun {"u"} => {incr p} }>] 的假设 [Hf]。

    接下来只需对函数 [f] 的调用进行推理。我们先展示如何一步步完成，随后定义一个名为
    [xappfun] 的策略以提高简洁性。为对 [incrtwice] 的剩余代码推理，我们首先用
    [xseq] 聚焦于第一次 [f()] 调用。 *)
  xseq.
(** 此时，我们可以移除前导的 [mkstruct]，展开 [wpgen_app] 的定义，并用 [xsimpl]
    化简所得命题。 *)
  xstruct. unfold wpgen_app. xsimpl.
(** 剩下要证明的是：在 [f] 的代码为 [fun {"u"} => {incr p}] 的假设下，[f()] 具有
    特定行为。我们可以像对顶层函数推理一样，调用 [xwp] 策略来推进证明。 *)
   xwp.
(** 剩下要对函数 [f] 的函数体代码（即指令 [incr p]）进行推理，使用 [xapp] 即可。 *)
  xapp.
(** 我们可以用类似的方式处理第二次 [f] 调用并完成证明。下面我们先引入一个策略来提取
    对局部函数调用进行推理的证明模式，然后在下一条引理中展示如何完成证明。 *)
Abort.

(** 策略 [xappfun] 适用于源自函数调用 [f v] 的公式，其中 [f] 是先前用 [xletval]
    处理过的局部函数。本质上，该策略将与 [f] 函数体关联的公式内联进来，并将其特化到
    实参 [v]。 *)

Lemma xappfun_lemma : forall t H Q,
  triple t H Q ->
  H ==> wpgen_app t Q.
Proof using. introv M. unfold wpgen_app. xsimpl*. Qed.

Tactic Notation "xappfun" :=
  xseq_xlet_if_needed; xstruct_if_needed; applys xappfun_lemma; xwp.

(** 让我们使用新策略 [xappfun] 重温之前的证明。 *)

Lemma triple_incrtwice_using_xletva_and_xapp_fun : forall (p:loc) (n:int),
  triple (incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp.
  xletval. intros f Hf. (* 对 [f] 的定义进行推理。 *)
  xappfun. (* 对第 1 次 [f] 调用进行推理。 *)
  xapp. (* 对第 1 次调用 [f] 所触发的 [incr] 调用进行推理。 *)
  xappfun. (* 对第 2 次 [f] 调用进行推理。 *)
  xapp. (* 对第 2 次调用 [f] 所触发的 [incr] 调用进行推理。 *)
  xsimpl. math. (* 结束证明。 *)
Qed.

(** 第一种方法的介绍到此结束。如上面的证明示例所示，对函数 [f] 的函数体推理两次会
    造成重复。第二种方法展示如何通过陈述并证明 [f] 的规约来避免重复。 *)

(* ----------------------------------------------------------------- *)
(** *** 2. 模块化地对局部函数进行推理 *)

(** 在第二种方法中，获得「[f] 的代码为 [fun {"u"} => {incr p}]」的假设后，我们立即
    用三元组为 [f] 确立一条规约，然后丢弃关于 [f] 代码的假设。 *)

Lemma triple_incrtwice_with_assert : forall (p:loc) (n:int),
  triple (incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
(** 证明的开头与之前相同。 *)
  xwp. xletval. intros f Hf.
(** 引入 [f] 后，立即断言该函数的规约。 *)
  assert (Sf : forall (m:int),
    triple <{ f () }> (p ~~> m) (fun _ => p ~~> (m+1))). {
(** 为确立此规约，我们内联 [f] 的代码。这是唯一需要内联 [f] 代码的地方。 *)
    intros. subst f.
(** 随后像往常一样完成对 [f] 的验证。 *)
    xwp. xapp. xsimpl. }
(** 我们引入了通过三元组刻画 [f] 行为的假设 [Sf]，现在可以清除关于 [f] 代码的假设。 *)
    clear Hf.
(** 剩余证明现在就如同 [f] 是顶层函数一样进行，使用 [xapp] 对每次 [f] 调用推理。 *)
  xapp.
  xapp.
  xsimpl.
  math.
Qed.

(** 策略 [xfun] 适用于源自形如 [let f = (fun x -> t1) in t2] 的项的公式。该策略
    模拟了对 [f] 期望规约的 [assert] 调用，它接收期望的函数规约作为实参。例如，在
    [incrtwice] 的证明中，我们会使用如下调用：

    xfun (fun f => forall (m:int),
      triple <{ f () }> (p ~~> m) (fun _ => p ~~> (m+1)))
*)

Lemma xfun_lemma : forall (Sof:val->Prop) H v1 F2of Q,
  Sof v1 ->
  (forall x, Sof x -> H ==> F2of x Q) ->
  H ==> wpgen_let (mkstruct (wpgen_val v1)) F2of Q.
Proof using. introv Sf M. applys xletval_lemma. intros ? ->. applys* M. Qed.

Tactic Notation "xfun" constr(Sof) :=
  let f := fresh in let Hf := fresh in
  xstruct_if_needed; applys (@xfun_lemma Sof).

(** 终于，我们可以展示 [incrtwice] 的优雅证明脚本了。 *)

Lemma triple_incrtwice_with_xfun : forall (p:loc) (n:int),
  triple (incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp.
(** 关键一步是调用 [xfun]，为局部函数 [f] 提供期望的规约。 *)
  xfun (fun (f:val) => forall (m:int),
    triple <{ f () }> (p ~~> m) (fun _ => p ~~> (m+1))).
(** 对局部函数 [f] 的验证与验证任何顶层函数完全类似。 *)
  { xwp. xapp. xsimpl. }
(** 接下来只需为该函数及其规约命名。 *)
  intros f Sf.
(** 证明的其余部分与之前相同。 *)
  xapp.
  xapp.
  xsimpl.
  math.
Qed.

(** 综上所述，我们介绍了用于对局部函数进行推理的策略 [xfun]，它采用了与顶层函数推理
    完全相同的机制。唯一的区别在于，规约不是作为独立引理提供，而是作为实参传给 [xfun]。
    使用 [xfun] 策略能够得到模块化证明，用户只需对局部函数的函数体处理一次。 *)

(* ----------------------------------------------------------------- *)
(** *** 3. 关于局部函数的习题 *)

(** 本节给出一个涉及验证含简单局部函数（即「后继」函数）程序的习题。

OCaml:

  fun n ->
    let f = (fun m -> m + 1) in
    let a = f 2 in
    f a
*)

Definition succtwice : val :=
  <{ fun 'n =>
       let 'f = (fun_ 'm => 'm + 1) in
       let 'a = 'f 'n in
       'f 'a }>.

(** **** 练习： 2 stars，标准，可选 (triple_succtwice_using_xletval)

    使用 [xletval] 和 [xappfun]（不要使用 [xfun]）验证函数 [succtwice]。 *)

Lemma triple_succtwice_using_xletval : forall (n:int),
  triple (succtwice n)
    \[]
    (fun r => \[r = n + 2]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (triple_succtwice_using_xfun)

    使用 [xfun] 验证函数 [succtwice]。 *)

Lemma triple_succtwice_using_xfun : forall (n:int),
  triple (succtwice n)
    \[]
    (fun r => \[r = n + 2]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 本章末尾附近还有一道更具挑战性的习题 [forloop]。即使不阅读「可选材料」一节的
    全部内容，也可以用 [xfun] 策略解决它。 *)

End ExampleLocalFunWpgen.

(* ================================================================= *)
(** ** 证明结构与证明自动化 *)

(** 看到形如 [xwp. xapp. xapp. xapp. xsimpl.] 的证明（其中策略的应用完全由待验证
    代码决定）时，读者可能会疑惑：为何不把 x-策略的自动化再向前推进一步？具体而言，
    为何不引入一个策略，尽可能多地反复应用相应的 x-策略？

    这样的策略（不妨称之为 [xgo]）确实可以定义，在紧凑证明短程序时也很顺手。然而，
    在验证非平凡程序时，它往往适得其反。原因如下。

    在非平凡的证明中，x-策略的调用并非连续出现，而是与用于消除附加条件的常规 Rocq
    策略交错在一起。通常，当对规约包含前置条件的函数进行推理时，[xapp] 会为每个
    前置条件生成一个子目标。设想有一段包含 3 次此类函数调用的序列，其证明脚本如下：

    xapp. { prove_side_1_1. } { prove_side_1_2. }
    xapp. { prove_side_2_1. } { prove_side_2_2. } { prove_side_2_3. }
    xapp. { prove_side_3_1. } { prove_side_3_2. } { prove_side_3_3. }

    若用一次 [xgo] 调用取代这 3 次 [xapp] 调用，乍看之下似乎是一种改进，但证明脚本
    会变成：

    xgo. { prove_side_1_1. } { prove_side_1_2. }
    { prove_side_2_1. } { prove_side_2_2. } { prove_side_2_3. }
    { prove_side_3_1. } { prove_side_3_2. } { prove_side_3_3. }

    使用 [xgo] 时，所有附加条件会一次性全部生成。为何这会带来问题？设想日后修改了
    代码或被调用函数的规约。重新运行使用 [xgo] 的证明脚本时，会新增一些证明义务，
    同时移除另一些。用户将没有直观办法判断各个证明义务分别来自哪一次函数调用。
    简言之，在非平凡证明中，为了稍微缩短脚本而使用 [xgo]，反而会大大增加证明脚本的
    维护难度。

    一种既能让证明脚本更简洁、又不损害可维护性的方法，是使用名为 [xstep] 的策略。
    调用 [xstep n] 会连续 [n] 次调用相应的 x-策略，但只允许其中最后一次生成子目标。
    借助 [xstep n]，既能合并连续的某些 x-策略调用，又强制保留所有参与组织证明脚本
    结构的 x-策略。

    一个有用的推广是策略 [xstep* n]，它与 [xstep n] 类似，区别在于最后一次之前的
    x-策略也允许生成子目标，只要这些子目标全都能由自动化求解。策略 [xgo*] 进而可以
    定义为取最大可能 [n] 值的 [xstep* n]，并检查所有代码均已处理完毕（即已到达
    [xsimpl] 处）。[xstep] 与 [xgo] 的使用示例超出本课程范围。 *)

(* ################################################################# *)
(** * 可选材料 *)

(* ================================================================= *)
(** ** 附加策略 [xconseq] 与 [xframe] *)

(** 策略 [xconseq] 应用弱化规则；从用户视角看，它将当前后置条件替换为更强的后置条件。
    也可以通过语法 [xconseq Q] 为该策略传入显式实参。

    该策略通过应用如下引理 [xconseq_lemma] 实现。 *)

Lemma xconseq_lemma : forall Q1 Q2 H F,
  H ==> mkstruct F Q1 ->
  Q1 ===> Q2 ->
  H ==> mkstruct F Q2.

(** **** 练习： 1 star，标准，可选 (xconseq_lemma)

    证明 [xconseq_lemma]。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Tactic Notation "xconseq" :=
  applys xconseq_lemma.

Tactic Notation "xconseq" constr(Q) :=
  applys xconseq_lemma Q.

(** 策略 [xframe] 用于在 [wpgen] 生成的公式上应用框架规则。语法 [xframe H] 指定要
    保留的堆谓词，而语法 [xframe_out H] 指定要框出（frame out）的堆谓词，其余部分
    均予保留。 *)

Lemma xframe_lemma : forall H1 H2 H Q Q1 F,
  H ==> H1 \* H2 ->
  H1 ==> mkstruct F Q1 ->
  Q1 \*+ H2 ===> Q ->
  H ==> mkstruct F Q.

(** **** 练习： 2 stars，标准，可选 (xframe_lemma)

    证明 [xframe_lemma]。请利用 [mkstruct] 的性质，不要尝试展开 [mkstruct] 的定义。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Tactic Notation "xframe" constr(H) :=
  eapply (@xframe_lemma H); [ xsimpl | | ].

Tactic Notation "xframe_out" constr(H) :=
  eapply (@xframe_lemma _ H); [ xsimpl | | ].

(** 下面通过一个示例演示 [xframe] 的用法。 *)

Module ProofsWithStructuralXtactics.
Import ExamplePrograms.
Open Scope wpgen_scope.

Lemma triple_incr_frame : forall (p q:loc) (n m:int),
  triple (trm_app incr p)
    (p ~~> n \* q ~~> m)
    (fun _ => (p ~~> (n+1)) \* (q ~~> m)).
Proof using.
  xwp.
(** 不直接调用 [xapp]，而是先将 [q ~~> m] 暂置一旁，专注于 [p ~~> n]。 *)
  xframe (p ~~> n). (* 等价于 [xframe_out (q ~~> m)]。

    随后便可在仅提及 [p ~~> n] 的更小状态中进行推理。 *)
  xapp. xapp. xapp.
(** 最后检查当前状态加上被框出的谓词 [q ~~> m] 后是否匹配所声称的后置条件。 *)
  xsimpl.
Qed.

End ProofsWithStructuralXtactics.

(* ================================================================= *)
(** ** 在局部函数内部递归求值 [wpgen] *)

Module WPgenRec.
Implicit Types vx vf : val.

(* ----------------------------------------------------------------- *)
(** *** 1. 让 [wpgen] 递归进入局部函数的动机 *)

(** 在本章截至目前的 [wpgen] 定义中，我们将构造 [trm_fun] 与 [trm_fix] 视为直接
    构造值的项，遵循与 [trm_val] 相同的模式：

    Fixpoint wpgen (t:trm) (Q:val->hprop) : hprop :=
      match t with
      | trm_val v      => Q v
      | trm_fun x t1   => Q (val_fun x t1)
      | trm_fix f x t1 => Q (val_fix f x t1)
      ...
      end.

    本节说明如何扩展 [wpgen] 的定义，使其递归进入函数定义的函数体内部。这样做并不会
    增强表达能力，因为用户原本就可以手动对形如 [val_fun] 或 [val_fix] 的函数值请求
    计算 [wpgen]。不过，让 [wpgen] 自动递归进入函数体能够简化 [xfun] 策略的实现并
    提升其效率。

    [wpgen] 的新定义具有如下形状，其中 [wpgen_fun] 与 [wpgen_fix] 的恰当定义将在
    后文引入。在下面的代码片段中，[vx] 表示函数可能被应用到的值，而 [vf] 表示与函数
    自身关联的值。当由 [trm_fix f x t1] 定义的函数在其函数体 [t1] 内部递归调用自身时，
    就会用到 [vf]。

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct match t with
      | trm_val v      => wpgen_val v
      | trm_fun x t1   => wpgen_fun (fun vx => wpgen ((x,vx)::E) t1)
      | trm_fix f x t1 => wpgen_fix (fun vf vx => wpgen ((f,vf)::(x,vx)::E) t1)
      ...
      end.
*)

(* ----------------------------------------------------------------- *)
(** *** 2. 递归进入局部函数的新 [wpgen] 定义 *)

(** 为简便起见，暂且假设替换语境 [E] 为空，并忽略谓词 [mkstruct] 的存在。我们的首要
    任务是用 [wpgen t1] 来给出 [wpgen (trm_fun x t1) Q] 的定义。

    令 [vf] 表示项 [trm_fun x t1] 求值所得的函数 [val_fun x t1]。堆谓词
    [wpgen (trm_fun x t1) Q] 应当断言后置条件 [Q] 对结果值 [vf] 成立，即 [Q vf]
    应当成立。

    与此前规定 [vf] 等于 [val_fun x t1] 不同，现在我们希望规定 [vf] 表示一个函数，
    其函数体以 [wpgen t1] 作为最弱前置条件。为此，我们将堆谓词
    [wpgen (trm_fun x t1) Q] 定义为 [\forall vf, \[P vf] \-* Q vf] 的形式，其中
    [P] 是一个精心设计的谓词，通过最弱前置条件描述该函数的行为。谓词 [P] 的具体定义
    将在下文给出。

    对 [vf] 进行全称量化的目的是向用户隐藏「[vf] 实际上就是 [val_fun x t1]」这一事实。
    将 [\forall vf, ...] 替换为 [let vf := val_fun x t1 in ...] 虽然也是正确的，
    但我们有意抽象掉 [t1] 的语法，因此对 [vf] 做全称量化。

    在堆谓词 [\forall vf, \[P vf] \-* Q vf] 中，魔杖的左侧形如 [\[P vf]]，旨在向
    用户提供关于函数体 [t1] 最弱前置条件的知识，使用户能够推导出针对局部函数 [vf] 的
    目标规约。

    具体而言，命题 [P vf] 应当使用户能够确立形如 [trm_app vf vx] 的应用的性质，其中
    [vf] 表示该函数，[vx] 表示函数所应用到的实参。

    为了弄清 [P] 的具体表述，回顾 [WPgen] 一章中用于对顶层函数进行推理的引理
    [triple_app_fun_from_wpgen] 会很有帮助。 *)

Parameter triple_app_fun_from_wpgen : forall vf vx x t1 H' Q',
  vf = val_fun x t1 ->
  H' ==> wpgen ((x,vx)::nil) t1 Q' ->
  triple (trm_app vf vx) H' Q'.

(** 上述引理允许我们从前提 [H' ==> wgen ((x,vx)::nil) t1 Q'] 确立应用
    [trm_app vf vx] 以 [H'] 为前置条件、[Q'] 为后置条件的三元组。

    因此，在形如 [\forall vf, \[P vf] \-* Q vf] 的谓词 [wpgen (trm_fun x t1) Q]
    的定义中，将 [P vf] 定义如下便十分自然：

    forall vx H' Q', (H' ==> wpgen ((x,vx)::nil) t1 Q') ->
                     triple (trm_app vf vx) H' Q'

    综上，[wpgen E t] 的定义如下。注意此处用 [E] 替换了 [nil]，以处理非空语境的情况。

  Fixpoint wpgen (E:ctx) (t:trm) : formula :=
    mkstruct match t with
    ...
    | trm_fun x t1 => fun Q =>
       let P vf :=
         (forall vx H' Q',
            H' ==> wpgen ((x,vx)::E) t1 Q' ->
            triple (trm_app vf vx) H' Q') in
       \forall vf, \[P vf] \-* Q vf
   ...
   end.
*)

(** [wpgen] 的实际定义使用了名为 [wpgen_fun] 的中间定义，如下所示：

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct match t with
      ...
      | trm_fun x t1 => wpgen_fun (fun vx => wpgen ((x,vx)::E) t1)
      ...
      end.

    其中 [wpgen_fun] 可以定义如下： *)

Definition wpgen_fun' (Fof:val->formula) : formula := fun Q =>
  \forall vf, \[forall vx H' Q',
                  H' ==> Fof vx Q' ->
                  triple (trm_app vf vx) H' Q']
              \-* Q vf.

(** 在上述定义中，方括号内关于 [vf] 的假设可以用 [wp] 替代 [triple] 来略作化简，
    从而消去 [H']。这一观察给出了更简洁的 [wpgen_fun] 定义。 *)

Definition wpgen_fun (Fof:val->formula) : formula := fun Q =>
  \forall vf, \[forall vx Q', Fof vx Q' ==> wp (trm_app vf vx) Q'] \-* Q vf.

(** **** 练习： 2 stars，标准，可选 (wpgen_fun_eq)

    证明 [wpgen_fun'] 等价于 [wpgen_fun]。 *)

Lemma wpgen_fun_eq :
  wpgen_fun = wpgen_fun'.
Proof using.
  unfold wpgen_fun, wpgen_fun'. applys fun_ext_2.
  intros Fof Q. applys himpl_antisym.
 { applys himpl_hforall_r. intros vf. xchange (hforall_specialize vf).
   xsimpl. intros M. rewrite hwand_hpure_l. xsimpl.
   introv. rewrite wp_equiv. applys M. xsimpl. }
 (* 在这里填写 *) Admitted.

(** [] *)

(** 与 [wpgen] 关联的其他辅助函数一样，我们为 [wpgen_fun] 引入自定义记法：用
    [Fun x := F] 表示 [wpgen_fun (fun x => F)]。 *)

Notation "'Fun' x ':=' F1" :=
  ((wpgen_fun (fun x => F1)))
  (at level 69, x name, right associativity,
  format "'[v' '[' 'Fun'  x  ':='  F1  ']' ']'").

(* ----------------------------------------------------------------- *)
(** *** 3. 递归函数的处理 *)

(** [wpgen] 为递归函数 [trm_fix f x t1] 生成的公式与非递归函数几乎完全相同。
    主要区别在于我们需要在语境中添加一条从名称 [f] 到值 [vf] 的绑定。与 [trm_fun]
    一样，堆谓词 [wpgen (trm_fix f x t1) Q] 形如 [\forall vf, \[P vf] \-* Q vf]。
    谓词 [P] 也与 [trm_fun] 的情况类似，唯一区别是语境 [E] 需要扩展两条而非一条绑定：
    一条用于实参，一条用于函数自身。具体而言，[P] 定义为：

    forall vx H' Q',
      H' ==> wpgen ((f,vf)::(x,vx)::E) t1 Q' ->
      triple (trm_app vf vx) H' Q'

    与 [wpgen_fun] 一样，我们可以通过消去 [H'] 使定义更简洁。具体定义如下： *)

Definition wpgen_fix (Fof:val->val->formula) : formula := fun Q =>
  \forall vf, \[forall vx Q', Fof vf vx Q' ==> wp (trm_app vf vx) Q'] \-* Q vf.

(** 然后将该定义整合进 [wpgen]，如下所示：

    Fixpoint wpgen (E:ctx) (t:trm) : formula :=
      mkstruct match t with
      | ..
      | trm_fix f x t1 => wpgen_fix (fun vf v => wpgen ((f,vf)::(x,v)::E) t1)
      | ..
      end
*)

(** 这里同样为 [wpgen_fix] 引入记法：用 [Fix f x := F] 表示
    [wpgen_fix (fun f x => F)]。 *)

Notation "'Fix' f x ':=' F1" :=
  ((wpgen_fix (fun f x => F1)))
  (at level 69, f name, x name, right associativity,
  format "'[v' '[' 'Fix'  f  x  ':='  F1  ']' ']'").

(* ----------------------------------------------------------------- *)
(** *** 4. 带局部函数处理的 [wpgen] 最终定义 *)

(** 包含对局部函数定义进行递归处理的 [wpgen] 最终定义如下所示。注意我们在此仅支持
    单参局部函数。若要妥善处理 n 元局部函数，需要一个嵌套递归函数来累积每个局部函数
    涉及的实参列表，这超出了本课程的范围。 *)

Fixpoint wpgen (E:ctx) (t:trm) : formula :=
  mkstruct match t with
  | trm_val v => wpgen_val v
  | trm_var x => wpgen_var E x
  | trm_fun x t1 => wpgen_fun (fun v => wpgen ((x,v)::E) t1)
  | trm_fix f x t1 => wpgen_fix (fun vf v => wpgen ((f,vf)::(x,v)::E) t1)
  | trm_app t1 t2 => wpgen_app (isubst E t)
  | trm_seq t1 t2 => wpgen_seq (wpgen E t1) (wpgen E t2)
  | trm_let x t1 t2 => wpgen_let (wpgen E t1) (fun v => wpgen ((x,v)::E) t2)
  | trm_if t0 t1 t2 => wpgen_if (isubst E t0) (wpgen E t1) (wpgen E t2)
  end.

(* ----------------------------------------------------------------- *)
(** *** 5. 用于函数推理的策略 *)

(** 本节精化策略 [xfun]，以体现新的 [wpgen] 定义省去了用户手动调用 [xwp] 来推理
    局部函数体这一事实。此处介绍的 [xfun] 策略既可以在提供局部函数规约的情况下调用，
    也可以在不提供规约的情况下调用。若未提供规约，则以与局部函数关联的公式作为其规约。
    该公式对应于该函数的「最一般规约」，利用它的效果与内联局部函数代码类似。

    首先介绍策略 [xfun S]，其中 [S] 描述局部函数的规约。典型调用形式为
    [xfun (fun (f:val) => forall ..., triple (f ..) .. ..)]。策略 [xfun S]
    生成两个子目标：第一个要求用户为该函数确立规约 [S]；第二个要求用户在「可假定该
    局部函数满足规约 [S]」的语境下，证明程序的其余部分正确。[xfun S] 的定义如下，
    无需理解其实现细节，使用示例将在后文给出。 *)

Lemma xfun_spec_lemma : forall (S:val->Prop) H Q Fof,
  (forall vf,
    (forall vx H' Q', (H' ==> Fof vx Q') -> triple (trm_app vf vx) H' Q') ->
    S vf) ->
  (forall vf, S vf -> (H ==> Q vf)) ->
  H ==> wpgen_fun Fof Q.
Proof using.
  introv M1 M2. unfold wpgen_fun. xsimpl. intros vf N.
  applys M2. applys M1. introv K. rewrite <- wp_equiv.
  applys himpl_trans_r K. applys N.
Qed.

Tactic Notation "xfun" constr(S) :=
  xseq_xlet_if_needed; xstruct_if_needed; applys xfun_spec_lemma S.

(** 其次介绍无参策略 [xfun]。它适用于形如 [H ==> wpgen_fun Fof Q] 的目标。
    策略 [xfun] 仅提供一条关于该局部函数的假设，用户随后可利用此假设对该函数的调用
    进行推理，效果如同在调用点内联了函数代码。实践中，无参 [xfun] 最适用于恰好被调用
    一次的局部函数。例如，[List.iter] 或 [List.map] 等高阶迭代器通常会传入一个仅出现
    一次的特设函数。 *)

Lemma xfun_nospec_lemma : forall H Q Fof,
  (forall vf,
     (forall vx H' Q', (H' ==> Fof vx Q') -> triple (trm_app vf vx) H' Q') ->
     (H ==> Q vf)) ->
  H ==> wpgen_fun Fof Q.
Proof using.
  introv M. unfold wpgen_fun. xsimpl. intros vf N. applys M.
  introv K. rewrite <- wp_equiv. applys himpl_trans_r K. applys N.
Qed.

Tactic Notation "xfun" :=
  xseq_xlet_if_needed; xstruct_if_needed; applys xfun_nospec_lemma.

(** 按照完全相同的模式，可以将 [xfun] 推广以处理递归函数。细节可见文件
    [LibSepReference.v]。 *)

(** 至此，我们完成了对能够递归处理局部非递归函数定义的 [wpgen] 版本的介绍。
    下面给出一个实际示例。 *)

(* ----------------------------------------------------------------- *)
(** *** 6. 用新版 [wpgen] 重温示例 *)

Module ExampleLocalFunWpgenRec.
Import DemoPrograms ExampleLocalFunWpgen.

(** 这里我们导入 [LibSepReference] 中的定义，它提供了与上文第 4 小节完全一致的
    递归进入函数体的 [wpgen] 定义，并针对这一递归版 [wpgen] 定义了所有其他 x-策略。 *)

Import LibSepReference.
Open Scope wp_scope.

(** 再次考虑示例程序 [myincr]，其代码如下：

OCaml:

  fun p ->
    let f = (fun () -> incr p) in
    f();
    f()
*)

(** 我们首先演示带显式规约调用 [xfun]。此处函数 [f] 被规约为对引用 [p] 执行自增。
    可以看到，函数 [f] 的函数体只验证了一次；对代码中两次 [f] 调用的推理都是依据
    我们在证明脚本中传给 [xfun] 的规约完成的。 *)

Lemma triple_incrtwice : forall (p:loc) (n:int),
  triple (trm_app incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp.
  xfun (fun (f:val) => forall (m:int),
    triple (f())
      (p ~~> m)
      (fun _ => p ~~> (m+1))); intros f Hf.
  { intros.
    applys Hf. (* [Hf] 是关于 [f] 函数体的假设名称 *)
    clear Hf.
    xapp. (* 利用 [triple_incr] *) xsimpl. }
  xapp. (* 利用 [Hf]。 *)
  xapp. (* 利用 [Hf]。 *)
  xsimpl. math.
Qed.

(** 接下来演示不带参数调用 [xfun]。作为局部函数假设出现的「通用规约」是一个以函数体
    最弱前置条件描述函数行为的命题。对函数调用进行推理时，可以调用这一通用规约，其效果
    等价于在调用点内联函数代码。下面的示例包含两次对函数 [f] 的调用。脚本无参调用
    [xfun]，随后两次 [f] 调用各自执行一次 [incr] 调用。因此，证明脚本中包含两次分别
    利用规约 [triple_incr] 的 [xapp] 调用。 *)

Lemma triple_incrtwice' : forall (p:loc) (n:int),
  triple (trm_app incrtwice p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp.
  xfun; intros f Hf.
  xapp. (* 利用 [Hf] *)
  xapp. (* 利用 [triple_incr] *)
  xapp. (* 利用 [Hf] *)
  xapp. (* 利用 [triple_incr] *)
  xsimpl. math.
Qed.

(* ----------------------------------------------------------------- *)
(** *** 7. 关于局部递归函数的习题 *)

(** 考虑一个利用局部函数编码 for 循环的程序。该程序推广了 [Repr] 一章中介绍的
    [repeat] 程序。循环函数接收循环边界 [a] 和 [b]，以及描述循环体的函数 [f] 作为
    实参。局部定义的递归函数 [g] 用于对范围从 [a]（含）到 [b]（不含）的每个整数 [i]
    执行 [f i]。

OCaml:

  fun a b f ->
    let g = (fix g i -> if i < b then (f i; g (i+1)) end) in
    g a
*)

Definition forloop : val :=
  <{ fun 'a 'b 'f =>
       let 'g = (fix_ 'g 'i =>
          let 'c = 'i < 'b in
          if 'c then
            'f 'i ;
            let 'j = 'i + 1 in
            'g 'j
          end) in
       'g 'a }>.

(** 与函数 [repeat] 一样，[forloop] 的规约借助类型为 [int->hprop] 的不变式 [I]
    表述。关于 [f] 的假设断言：调用 [f i] 将满足 [I i] 的状态转换到满足 [I (i+1)]
    的状态。为简便起见，我们仅在 [a <= b] 的情况下为该函数给出规约。 *)

(** **** 练习： 4 stars，标准，特别有用 (triple_forloop)

    验证函数 [forloop]。提示：向 [xfun] 提供 [g] 的规约。可使用序列
    [intros i. induction_wf IH: (upto b) i. intros Hi.] 建立归纳。此外，
    证明中的某处会用到 [math_rewrite] 策略。 *)

Lemma triple_forloop : forall (I:int->hprop) (a b:int) (f:val),
  a <= b ->
  (forall i, a <= i <= b ->
    triple (f i)
      (I i)
      (fun u => I (i+1))) ->
  triple (forloop a b f)
    (I a)
    (fun r => I b).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End ExampleLocalFunWpgenRec.
End WPgenRec.

(* ================================================================= *)
(** ** 历史注记 *)

(** 许多面向霍尔逻辑的验证工具都基于最弱前置条件生成器。通常，这类工具以带有规约和
    不变式注解的源代码作为输入，生成一个蕴含程序正确性的逻辑公式。该逻辑公式通常以
    一阶逻辑表达，并由【SMT 求解器|SMT Solver】等自动化工具求解。

    与之不同，本章介绍的最弱前置条件生成器作用于无注解代码，因此生成的逻辑公式完全
    不依赖于规约与不变式。这种可以系统构造的公式在文献中称为「【特征公式|Characteristic Formula】」。
    特征公式的概念最早由 [Hennessy and Milner 1985] (in Bib.v) 在【进程演算|Process Calculus】
    工作中引入，随后由 [Honda, Berger, and Yoshida 2006] (in Bib.v) 首次应用于程序逻辑，
    并由 [Charguéraud 2010] (in Bib.v) 在其博士论文工作中引入分离逻辑，由此催生了 CFML。

    一般而言，特征公式不仅为程序语义提供了可靠的描述，也提供了完备的描述。在
    Charguéraud 的博士论文中，完备性是在纸面上证明的，而 Rocq 中的机械化证明仅针对
    简单的 IMP 语言给出。即便在 Rocq 中证明了形如 [wp t Q ==> wpgen t Q] 的结果，
    这样的完备性结果也相对不能令人满意：该蕴含式仅断言若程序具有某种行为，则程序逻辑
    可用于确立该程序具有该行为，但它并未刻画存在具备【局部推理|Local Reasoning】
    （即最大限度利用框架规则）的【优雅】分离逻辑证明。 *)

(* 2026-12-11 18:05 *)
