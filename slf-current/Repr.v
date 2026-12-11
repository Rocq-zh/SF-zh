(** * Repr: 表示谓词 *)

Set Implicit Arguments.
From SLF Require Import LibSepReference.
Import ProgramSyntax DemoPrograms.
From SLF Require Import Basic.
Open Scope liblist_scope.

Implicit Types n m : int.
Implicit Types p q s c : loc.
Implicit Types x : val.

(* ################################################################# *)
(** * 初读 *)

(** 上一章（[Basic]）介绍了操纵单个可变单元的简单程序。本章聚焦于操纵可变数据
    结构（如列表与树）的程序的规约与验证。在分离逻辑中，这类数据结构使用
    【表示谓词|Representation Predicate】来规约。

    表示谓词是一种描述可变数据结构的【堆谓词|Heap Predicate】。例如，堆谓词 [MList L p]
    描述一个可变链表，其表头单元位于位置 [p]，元素由 Rocq 列表 [L] 描述。在本章中，
    我们将学习如何定义 [MList]，以及如何使用该谓词来规约和验证操作可变链表的函数。
    我们还将研究可变树的表示谓词，以及带有内部状态的计数器函数的表示谓词。

    正如 [Preface] 中所说明的，本章与后续所有章节一样，分为三个部分：

    - 【初读|First Pass】部分仅介绍最核心的思想。
    - 【更多细节|More Details】部分提供补充材料，更深入地阐释关键结果的含义与推论。
      默认情况下，读者最终应阅读这一部分的全部内容。
    - 【选读材料|Optional Material】部分包含更进阶的内容，面向有余力深入钻研的读者。

    在推导证明的过程中，我们还将引入几个新的策略：

    - [xpull]：从 [==>] 的左侧提取纯事实与量词。
    - [xchange E]：利用结论形如 [H1 ==> H2] 或 [H1 = H2] 的引理 [E]。
    - [xchange <- E]：当引理 [E] 的结论形如 [H1 = H2] 时，利用蕴含式 [H2 ==> H1]。
    - [xchanges]：先执行 [xchange] 再执行 [xsimpl] 的简写。
    - [xfun]：用于对函数定义进行推理。
    - [xtriple]：用于为抽象函数确立规约。
    - [introv]（TLC 策略）：类似于 [intros]，但只需为假设命名，而无需为所有变量命名。
    - [rew_list]（TLC 策略）：用于正规化列表表达式。

    此外，TLC 策略与大多数 x-策略后都可以加上星号以调用 [eauto]。例如，[xsimpl*] 是
    [xsimpl; eauto] 的简写。星号可使证明脚本更加简洁，但所有习题都可以不使用该特性完成。 *)

(* ================================================================= *)
(** ** 列表的表示谓词 *)

(** 可变列表与树的实现需要使用【记录体|Record】。为简便起见，字段名用自然数表示。例如，
    为表示带有表头（head）与表尾（tail）字段的列表单元，我们将 [head] 定义为常量 0，
    将 [tail] 定义为常量 1。 *)

Definition head : field := 0%nat.
Definition tail : field := 1%nat.

(** 堆谓词 [p ~~~>`{ head := x; tail := q }] 描述分配在位置 [p] 的一个记录体，其
    head 字段存储 [x]，tail 字段存储 [q]。箭头 [~~~>] 由框架提供，用于描述记录体。
    记法 [`{...}] 是表示「字段名与任意类型值之二元组列表」的便捷写法。（关于记录体形式化
    的更多细节，参见 [Records]。）

    可变列表由一串单元组成。每个单元存储一个表尾指针，指向链中的下一个单元。最后一个单元
    在其 tail 字段中存储 [null] 值。

    堆谓词 [MList L p] 描述表头单元位于位置 [p]、元素由列表 [L] 描述的列表。该谓词对 [L]
    的结构递归定义如下：

    - 若 [L] 为空，则 [p] 为空指针。
    - 若 [L] 形如 [x::L']，则 [p] 非空，[p] 的 head 字段包含 [x]，tail 字段包含指针 [q]，
      且 [MList L' q] 描述该列表的表尾。

    这一定义形式化如下。 *)

Fixpoint MList (L:list val) (p:loc) : hprop :=
  match L with
  | nil => \[p = null]
  | x::L' => \exists q, (p ~~~> `{ head := x; tail := q}) \* (MList L' q)
  end.

(* ================================================================= *)
(** ** [MList] 的替代刻画 *)

(** 直接使用 [MList] 进行证明可能略显繁琐，这主要是因为 Rocq 对重新折叠定义的支持有限。
    实践中，显式地陈述复述 [MList] 定义的等式更为方便：一条对应 [nil] 情况，一条对应
    [cons] 情况。 *)

Lemma MList_nil : forall p,
  (MList nil p) = \[p = null].
Proof using. auto. Qed.

Lemma MList_cons : forall p x L',
  MList (x::L') p =
  \exists q, (p ~~~> `{ head := x; tail := q}) \* (MList L' q).
Proof using. auto. Qed.

(** 此外，在证明中，将 [MList L p] 的定义改写为按指针 [p] 是否为空进行分类讨论的形式也
    非常有用。这与编程模式 [if p == null then ... else ...] 相对应。这一对 [MList L p]
    的替代刻画断言如下：

    - 若 [p] 为空，则 [L] 为空列表。
    - 否则，[L] 分解为 [x::L']，[p] 的 head 字段包含 [x]，tail 字段包含指针 [q]，且
      [MList L' q] 描述该列表的表尾。 *)

(** 如下所示，对应的引理使用 [If P then X else Y] 构造来陈述。该构造推广了 Rocq 的
    [if b then X else Y] 构造，允许基于命题 [P] 而非布尔值 [b] 进行分支判断。[If] 构造
    借助了经典逻辑，由 TLC 库提供。策略 [case_if] 可方便地对 [P] 的真假执行分类讨论。 *)

Lemma MList_if : forall (p:loc) (L:list val),
      (MList L p)
  ==> (If p = null
        then \[L = nil]
        else \exists x q L', \[L = x::L']
             \* (p ~~~> `{ head := x; tail := q}) \* (MList L' q)).
(** 此证明略偏技术性，初次阅读时可以跳过。 *)
Proof using. (* 在这里填写 *) Admitted.

(** 请注意，[MList_if] 中蕴含式的反向蕴含同样成立，但我们不需要它，因此此处不作证明。
    在本课程的其余部分，我们将不再展开 [MList] 的定义，而只使用 [MList_nil]、[MList_cons]
    和 [MList_if]。因此我们将 [MList] 的定义设为不透明，以防止 Rocq 执行不必要的化简。 *)

Global Opaque MList.

(* ================================================================= *)
(** ** 两个可变列表的原地拼接 *)

(** 函数 [append] 接收两个实参：指向非空列表的指针 [p1]，以及指向另一个（可能为空的）列表的
    指针 [p2]。该函数更新第一个列表的最后一个单元，使其 tail 指向 [p2] 的表头单元。
    操作完成后，指针 [p1] 指向的列表即为两个输入列表拼接的结果。

OCaml:

    let rec append p1 p2 =
      if p1.tail == null
        then p1.tail <- p2
        else append p1.tail p2
*)

Definition append : val :=
  <{ fix 'f 'p1 'p2 =>
       let 'q1 = 'p1`.tail in
       let 'b = ('q1 = null) in
       if 'b
         then 'p1`.tail := 'p2
         else 'f 'q1 'p2 }>.

(** [append] 函数的规约与验证如下所示。这一证明模式在许多列表操作函数中都很具代表性，
    因此请务必花时间逐行单步演练该证明。后续多道习题都会用到非常相似的证明模式。 *)

Lemma triple_append : forall (L1 L2:list val) (p1 p2:loc),
  p1 <> null ->
  triple (append p1 p2)
    (MList L1 p1 \* MList L2 p2)
    (fun _ => MList (L1++L2) p1).
Proof using.
(** TLC 策略 [introv] 非常实用，它允许为假设显式命名，而不必为引理陈述中已经命名的变量
    重复命名。 *)
  introv N.
(** 归纳原理为 [L1] 的表尾提供归纳假设。谓词 [list_sub L1' L1] 断言存在某个 [x]，使得
    [L1] 分解为 [x::L1']。 *)
  gen p1. induction_wf IH: list_sub L1. intros. xwp.
(** 证明伊始，我们利用前提 [p1 <> null] 揭示 [p1] 的表头单元。 *)
  xchange (MList_if p1). case_if.
(** 使用 [xpull] 提取存在量化的变量：令 [q1] 表示 [p1] 的表尾指针，[x] 表示 [L1] 的表头
    元素，[L1'] 表示 [L1] 的表尾。 *)
  xpull.
(** 策略 [intros ->] 是 [intros E; rewrite E; clear E] 的简写。 *)
  intros x q1 L1' ->.
(** 接下来对 if 语句进行推理。 *)
  xapp. xapp. xif; intros Cq1.
(** 若 [q1] 为空，则 [L1'] 为空列表。 *)
  { xchange (MList_if q1). case_if. xpull.
    intros ->.
(** 在此情况下，我们先对赋值语句进行推理，再重新折叠表头单元。为此，我们利用策略
    [xchange <- MList_cons]，它与 [xchange MList_cons] 类似，但以反方向使用 [MList_cons]
    所断言的等式。 *)
    xapp. xchange <- MList_cons.
(** 上述步骤中，[xchange] 直接消除了目标，因为操作后的左侧恰好与右侧匹配。若想查看细节，
    可将这一行脚本改为：[xapp. eapply himpl_trans. xchange <- MList_cons. apply himpl_refl.] *)
    }
(** 否则，若 [q1] 非空，我们使用归纳假设对递归调用进行推理，再重新折叠表头单元。 *)
  { xapp. xchange <- MList_cons. }
Qed.

(* ================================================================= *)
(** ** 链表的智能构造子 *)

(** 接下来我们为链表引入两个【智能构造子|Smart Constructor】，称为 [mnil] 与 [mcons]。
    操作 [mnil()] 创建一个空列表，其实现仅返回 [null] 值。其规约断言返回值是一个满足
    [MList nil p] 的指针 [p]。在下面的规约中，请回忆 [funloc p => H] 是
    [fun (r:val) => \exists (p:loc), \[r = val_loc p] \* H] 的记法。 *)

Definition mnil : val :=
  <{ fun 'u =>
       null }>.

(** 注：理论上我们可以将 [mnil] 表示为一个常量，而非接受单元类型实参的函数。然而，将其
    视为与所有其他示例程序一样的函数，有助于保持框架极简。 *)

Lemma triple_mnil :
  triple (mnil ())
    \[]
    (funloc p => MList nil p).
Proof using.
  xwp.
(** 我们需要证明：在空前置条件下，值 [null] 满足后置条件
    [fun (r:val) => \exists (p:loc), \[r = val_loc p] \* (MList nil p)]。如策略 [xval]
    所示，这等价于证明前置条件 [\[]] 蕴含 [exists p, \[null = val_loc p] \* (MList nil p)]。 *)
  xval.
(** 为完成证明，只需将 [p] 实例化为 [null]，并论证 [MList nil null] 可以凭空构造出来。
    这确实成立，因为 [MList nil null] 等价于 [\[]]。第一步是以假设 [E] 的形式显式得到
    这一等价关系。实例化断言 [forall p, MList nil p = \[p = null]] 的引理 [MList_nil]，
    即可得到等式 [MList nil null = \[null = null]]。 *)
  generalize (MList_nil null). intros E.
(** 接着调用 [xchange <- E]。以证明 [null = null] 为代价，该策略将空堆谓词 [\[]] 替换为
    [MList nil null]。 *)
  xchange <- E. { auto. }
(** 至此，策略 [xsimpl] 能够自动将 [p] 实例化为 [null]，而 [auto] 检验 [null = null]。 *)
   xsimpl. auto.
Qed.

(** 使用策略 [xchanges] 可大幅缩短上述证明，它是 [xchange <- E] 后接 [xsimpl] 的简写。
    事实上，我们甚至可以使用 [xchanges* <- E] 来调用 [xchanges <- E] 后接 [eauto]。 *)

Lemma triple_mnil' :
  triple (mnil ())
    \[]
    (funloc p => MList nil p).
Proof using. xwp. xval. xchanges* <- (MList_nil null). Qed.

#[global] Hint Resolve triple_mnil : triple.

(** 请注意，规约 [triple_mnil] 在任何地方都未提及 [null] 指针。因此，该规约抽象掉了
    可变列表内部表示的实现细节。 *)

(** 操作 [mcons x q] 创建一个新的列表单元，其 head 字段为 [x]，tail 字段为 [q]。
    其实现分配并初始化一个包含两个字段的新记录体。分配操作利用了代码中写作
    [`{ head := 'x; tail := 'q }] 的分配构造，它实际上是名为 [val_new_hrecord_2] 的
    原始操作的记法。记录体构造的细节将在 [Record] 中说明，现阶段无需了解。 *)

Definition mcons : val :=
  <{ fun 'x 'q =>
       `{ head := 'x; tail := 'q } }>.

(** 操作 [mcons] 有两种规约。第一种说明它产生一个由记录体堆谓词描述的记录体。 *)

Lemma triple_mcons : forall x q,
  triple (mcons x q)
    \[]
    (funloc p => p ~~~> `{ head := x ; tail := q }).

(** 要证明该引理，我们需要知道记录体分配操作实际上是调用 [val_new_hrecord_2] 的记法，
    因此需要调用名为 [triple_new_hrecord_2] 的库引理来推理这次调用。（别担心：这种证明
    模式不会出现在习题中！） *)
Proof using. xwp. xapp triple_new_hrecord_2; auto. xsimpl*. Qed.

(** 第二种规约断言 [mcons] 可用于扩展可变列表。它假设实参 [q] 附带形如 [Mlist q L]
    的列表表示，并规约函数 [mcons] 产生表示谓词 [Mlist p (x::L)]。第二种规约可由第一种
    推导得出，方法是用策略 [xchange] 折叠表示谓词 [MList]。 *)

Lemma triple_mcons' : forall L x q,
  triple (mcons x q)
    (MList L q)
    (funloc p => MList (x::L) p).
Proof using.
  intros. xapp triple_mcons.
  intros p. xchange <- MList_cons. xsimpl*.
Qed.

(** 实践中，第二种规约比第一种更常用，因此我们将其注册到 [xapp] 的提示数据库中。
    需要时仍可调用 [xapp triple_mcons] 来使用第一种规约。 *)

#[global] Hint Resolve triple_mcons' : triple.

(** 下文将考察若干经典的可变列表操作，每个示例都展示一种惯用的证明模式。 *)

(* ================================================================= *)
(** ** 列表的复制函数 *)

(** 函数 [mcopy] 接收一个可变链表，借助函数 [mnil] 和 [mcons] 构建它的一个独立副本。

OCaml:

    let rec mcopy p =
      if p == null
        then mnil ()
        else mcons (p.head) (mcopy p.tail)
*)

Definition mcopy : val :=
  <{ fix 'f 'p =>
       let 'b = ('p = null) in
       if 'b
         then mnil ()
         else
           let 'x = 'p`.head in
           let 'q = 'p`.tail in
           let 'q2 = ('f 'q) in
           mcons 'x 'q2 }>.

(** [mcopy] 的前置条件要求一个由 [MList L p] 描述的链表。后置条件断言该函数除保留原
    列表 [MList L p] 外，还返回一个指针 [p'] 及由 [MList L p'] 描述的新列表。两个列表
    完全不相交且相互独立，这一点由【分离合取|Separating Conjunction】符号（星号）刻画。 *)

Lemma triple_mcopy : forall L p,
  triple (mcopy p)
    (MList L p)
    (funloc p' => (MList L p) \* (MList L p')).

(** 证明结构与前面的例子类似。单步演练脚本时，请留意以下几处：
    - [mnil] 产生形如 [MList nil p'] 的空列表，
    - 递归调用产生形如 [MList L' q'] 的列表，以及
    - [mcons] 产生形如 [MList (x::L') p'] 的列表。 *)
Proof using.
  intros. gen p. induction_wf IH: list_sub L.
  xwp. xapp. xchange MList_if. xif.
  { intros C.
(** 请注意，[C] 实际上是 [val_loc p = val_loc null]，而非简单的 [p = null]。这解释了为何
    调用 [subst] 毫无作用。如有需要，可使用 TLC 策略 [inverts C] 或 [invert C] 来利用该
    等式。不过在这个具体的证明中，我们并不需要这样做。 *)
    case_if. (* 自动排除 [p <> null] 的情况 *)
    xpull. intros E. subst L.
    xapp. xsimpl. { auto. }
    subst. xchange <- MList_nil. auto. }
  { intros C. case_if. (* 自动排除 [p = null] 的情况 *)
    xpull. intros x q L' E. subst L.
    xapp. xapp. xapp. intros q'.
    xapp. intros p'.
    xchange <- MList_cons. xsimpl. auto. }
Qed.

(** Rocq 专家通常会以如下更紧凑的方式编写同一证明脚本。回忆一下，可以用记号 [->] 代替新
    名称来表示即时替换，且策略后的星号表示调用 [eauto]。 *)

Lemma triple_mcopy' : forall L p,
  triple (mcopy p)
    (MList L p)
    (funloc p' => (MList L p) \* (MList L p')).
Proof using.
  intros. gen p. induction_wf IH: list_sub L.
  xwp. xapp. xchange MList_if. xif; intros C; case_if; xpull.
  { intros ->. xapp. xsimpl*. subst. xchange* <- MList_nil. }
  { intros x q L' ->. xapp. xapp. xapp. intros q'.
    xapp. intros p'. xchange <- MList_cons. xsimpl*. }
Qed.

(* ================================================================= *)
(** ** 列表的求长函数 *)

(** 函数 [mlength] 计算可变链表的长度。

OCaml:

    let rec mlength p =
      if p == null
        then 0
        else 1 + mlength p.tail
*)

Definition mlength : val :=
  <{ fix 'f 'p =>
       let 'b = ('p = null) in
       if 'b
         then 0
         else (let 'q = 'p`.tail in
               let 'n = 'f 'q in
               'n + 1) }>.

(** **** 练习： 3 stars，标准，特别有用 (triple_mlength)

    证明函数 [mlength] 的正确性。提示：使用策略 [rew_list] 正规化列表表达式，特别是用来
    证明 [length L' + 1 = length (x :: L')]。 *)

Lemma triple_mlength : forall L p,
  triple (mlength p)
    (MList L p)
    (fun r => \[r = val_int (length L)] \* (MList L p)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 列表求长函数的另一种实现 *)

(** 本节考察 [mlength] 的另一种实现，它使用一个辅助引用单元记录目前遍历过的单元数。
    该实现递归遍历列表，每经过一个单元就将引用单元的内容加一。

OCaml:

    let rec listacc c p =
      if p == null
        then ()
        else (incr c; listacc c p.tail)

    let mlength' p =
      let c = ref 0 in
      listacc c p;
      !c
*)

Definition acclength : val :=
  <{ fix 'f 'c 'p =>
       let 'b = ('p <> null) in
       if 'b then
         incr 'c;
         let 'q = 'p`.tail in
         'f 'c 'q
       end }>.

Definition mlength' : val :=
  <{ fun 'p =>
       let 'c = ref 0 in
       acclength 'c 'p;
       get_and_free 'c }>.

(** （回忆一下，[get_and_free] 定义于 [Basic]。） *)

(** **** 练习： 3 stars，标准，特别有用 (triple_mlength')

    证明函数 [mlength'] 的正确性。提示：首先陈述一个引理 [triple_acclength] 以表达
    递归函数 [acclength] 的规约。在应用良基归纳策略前，请务必泛化适当的变量。接着完成
    规约 [triple_mlength'] 的证明，使用 [xapp triple_acclength] 对辅助函数的调用进行
    推理。回忆一下，[rew_list] 可将 [length (x :: L')] 化简为 [length L' + 1]，而 [math]
    可用来证明诸如 [(n + 1) + m = n + (m + 1)] 的算术等式。 *)

(* 在这里填写 *)

Lemma triple_mlength' : forall L p,
  triple (mlength' p)
    (MList L p)
    (fun r => \[r = val_int (length L)] \* (MList L p)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 列表的释放函数 *)

(** 操作 [mfree] 释放给定列表中的所有单元。每个单元都是一个记录体，可使用原始操作
    [delete] 释放。释放列表的实现方式是递归遍历列表，在读取每个单元的表尾指针后对其调用
    [delete]。

OCaml:

    let rec mfree p =
      if p != null then begin
        let q = p.tail in
        delete p;
        mfree q
      end
*)

Definition mfree : val :=
  <{ fix 'f 'p =>
       let 'b = ('p <> null) in
       if 'b then
         let 'q = 'p`.tail in
         delete 'p;
         'f 'q
       end }>.

(** [mfree] 的前置条件要求一个完整列表 [MList L p]。后置条件为空：整个列表均被销毁。 *)

(** **** 练习： 3 stars，标准，特别有用 (Triple_mfree)

    验证函数 [mfree]。 *)

Lemma triple_mfree : forall L p,
  triple (mfree p)
    (MList L p)
    (fun _ => \[]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 列表的原地反转函数 *)

(** 函数 [mrev] 接收指向可变列表的指针，并返回指向反转后列表（即元素按相反顺序排列的列表）
    的指针。输入列表的单元会被复用来构造输出列表，这种操作称为「原地」（in place）操作。

OCaml:

    let rec mrev_aux p1 p2 =
      if p2 == null
        then p1
        else (let p3 = p2.tail in
              p2.tail <- p1;
              mrev_aux p2 p3)

    let mrev p =
      mrev_aux null p
*)

Definition mrev_aux : val :=
  <{ fix 'f 'p1 'p2 =>
       let 'b = ('p2 = null) in
       if 'b
         then 'p1
         else (
           let 'p3 = 'p2`.tail in
           'p2`.tail := 'p1;
           'f 'p2 'p3) }>.

Definition mrev : val :=
  <{ fun 'p =>
       mrev_aux null 'p }>.

(** **** 练习： 4 stars，标准，可选 (triple_mrev)

    证明函数 [mrev_aux] 和 [mrev] 的正确性。提示：此处同样先陈述一个引理 [triple_mrev_aux]
    以表达递归函数 [mrev_aux] 的规约。在应用良基归纳策略前，请务必泛化适当的变量。

    接着使用 [xapp triple_mrev_aux] 完成 [triple_mrev] 的证明。提示：在 [triple_mrev] 中，
    你需要使用 [xchange <- (MList_nil null)] 凭空构造一个空列表。此外，务必在 [xsimpl] 之前
    调用 [rew_list]，否则 [xsimpl] 可能无法猜出正确的存在性变量。若想在形如
    [H1 ==> (\exists x, H2)] 的目标中显式指定见证 [x]，也可以使用语法 [xsimpl v]。 *)

(* 在这里填写 *)

Lemma triple_mrev : forall L p,
  triple (mrev p)
    (MList L p)
    (funloc q => MList (rev L) q).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 更多细节 *)

(** 本章其余部分展示更进阶的数据结构与算法的形式化验证。本书后续章节则讲解如何构建我们
    迄今一直使用的程序验证框架。

    这两个方面完全正交。因此，若你有时间且对程序验证的实践方面感兴趣，应在继续之前完成
    本章内容。另一方面，若你急于深入学习分离逻辑本身的构造，也可放心直接进入下一章，
    日后再回头阅读本章。 *)

(* ================================================================= *)
(** ** 用列表与大小表示的栈 *)

Module SizedStack.

(** 本节考察一种支持常数时间访问栈大小的可变栈实现。该栈结构由一个双字段记录体构成，
    分别存储指向可变链表的指针以及记录该链表长度的整数。实现包括用于分配空栈的函数
    [create]、用于读取大小的函数 [sizeof]，以及用于操纵栈顶的函数 [push]、[top] 和
    [pop]。

OCaml:

    type 'a stack = {
      data : 'a list;
      size : int }

    let create () =
      { data = null;
        size = 0 }

    let sizeof s =
      s.size

    let push p x =
      s.data <- mcons x s.data;
      s.size <- s.size + 1

    let top s =
      let p = s.data in
      p.head

    let pop s =
      let p = s.data in
      let x = p.head in
      let q = p.tail in
      delete p;
      s.data <- q in
      s.size <- s.size - 1;
      x
*)

(** 我们引入常量 [data] 和 [size] 作为类型 ['a stack] 的记录体字段标识符。 *)

Definition data : field := 0%nat.
Definition size : field := 1%nat.

(** 栈的表示谓词形如 [Stack L s]，其中 [s] 表示描述该栈的记录体位置，[L] 表示栈中存储的
    元素列表。底层的可变列表由 [MList L p] 描述，其中 [p] 是记录体第一个字段所存的位置。
    [Stack] 的定义如下。 *)

Definition Stack (L:list val) (s:loc) : hprop :=
  \exists p, s ~~~>`{ data := p; size := length L } \* (MList L p).

(** 请注意，谓词 [Stack] 并不暴露可变列表的位置，该位置在定义中受到存在量化。它也不暴露
    栈的大小，因为该值可由 [length L] 得到。我们先从 [create] 和 [sizeof] 的规约与验证
    开始。 *)

Definition create : val :=
  <{ fun 'u =>
      `{ data := null; size := 0 } }>.

Lemma triple_create :
  triple (create ())
    \[]
    (funloc s => Stack nil s).
Proof using.
  xwp. xapp triple_new_hrecord_2; auto. intros s.
  unfold Stack. xsimpl*. xchange* <- (MList_nil null).
Qed.

(** 操作 [sizeof] 返回栈的 [size] 字段的内容。 *)

Definition sizeof : val :=
  <{ fun 'p =>
      'p`.size }>.

Lemma triple_sizeof : forall L s,
  triple (sizeof s)
    (Stack L s)
    (fun r => \[r = length L] \* Stack L s).
Proof using.
  xwp. unfold Stack. xpull. intros p. xapp. xsimpl*.
Qed.

(** 操作 [push] 扩展列表表头并将 [size] 字段加一。 *)

Definition push : val :=
  <{ fun 's 'x =>
       let 'p = 's`.data in
       let 'p2 = mcons 'x 'p in
       's`.data := 'p2;
       let 'n = 's`.size in
       let 'n2 = 'n + 1 in
       's`.size := 'n2 }>.

(** **** 练习： 3 stars，标准，特别有用 (triple_push)

    证明以下 [push] 操作的规约。 *)

Lemma triple_push : forall L s x,
  triple (push s x)
    (Stack L s)
    (fun u => Stack (x::L) s).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 操作 [pop] 提取列表表头的元素，将 [data] 字段更新为列表表尾，并将 [size] 字段减一。 *)

Definition pop : val :=
  <{ fun 's =>
       let 'p = 's`.data in
       let 'x = 'p`.head in
       let 'p2 = 'p`.tail in
       delete 'p;
       's`.data := 'p2;
       let 'n = 's`.size in
       let 'n2 = 'n - 1 in
       's`.size := 'n2;
       'x }>.

(** **** 练习： 4 stars，标准，特别有用 (triple_pop)

    证明以下 [pop] 操作的规约。提示：你需要像上面的证明那样展开 [Stack] 的定义，并在
    适当之处对 [L] 进行解构。 *)

Lemma triple_pop : forall L s,
  L <> nil ->
  triple (pop s)
    (Stack L s)
    (fun x => \exists L', \[L = x::L'] \* Stack L' s).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 操作 [top] 提取列表表头的元素。 *)

Definition top : val :=
  <{ fun 's =>
       let 'p = 's`.data in
       'p`.head }>.

(** **** 练习： 2 stars，标准，可选 (triple_top)

    证明以下 [top] 操作的规约。 *)

Lemma triple_top : forall L s,
  L <> nil ->
  triple (top s)
    (Stack L s)
    (fun x => \exists L', \[L = x::L'] \* Stack L s).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End SizedStack.

(* ================================================================= *)
(** ** 树表示谓词 [MTree] 的形式化 *)

(** 本节将链表中介绍的思想推广到在节点中存储整数值的二叉树。正如可变列表是相对于 Rocq 的
    纯函数式列表来规约的，可变二叉树也相对于 Rocq 树来规约。

    考虑以下类型 [tree] 的归纳定义。叶节点由构造子 [Leaf] 表示，内部节点形如
    [Node n T1 T2]，其中 [n] 为整数，[T1] 和 [T2] 为它的两棵子树。 *)

Inductive tree : Type :=
  | Leaf : tree
  | Node : int -> tree -> tree -> tree.

Implicit Types T : tree.

(** 在操纵可变树的程序中，空树使用 [null] 指针表示，节点在内存中用三单元记录体表示。
    第一个字段「item」存储一个整数；另外两个字段「left」和「right」分别存储指向左子树和
    右子树的指针。 *)

Definition item : field := 0%nat.
Definition left : field := 1%nat.
Definition right : field := 2%nat.

(** 堆谓词 [p ~~~>`{ item := n; left := p1; right := p2 }] 描述分配在位置 [p] 的记录体，
    存储整数 [n] 以及两个指针 [p1] 和 [p2]。

    类型为 [hprop] 的表示谓词 [MTree T p] 断言：根节点位于位置 [p] 的可变树结构描述了
    逻辑树 [T]。该谓词对 [T] 的结构递归定义如下：

    - 若 [T] 为 [Leaf]，则 [p] 为空指针。
    - 若 [T] 为节点 [Node n T1 T2]，则 [p] 非空，且在位置 [p] 处存在一个字段内容为
      [n]、[p1] 和 [p2] 的记录体，其中 [MTree T1 p1] 和 [MTree T2 p2] 分别描述两棵子树。 *)

Fixpoint MTree (T:tree) (p:loc) : hprop :=
  match T with
  | Leaf => \[p = null]
  | Node n T1 T2 => \exists p1 p2,
         (p ~~~>`{ item := n; left := p1; right := p2 })
      \* (MTree T1 p1)
      \* (MTree T2 p2)
  end.

(* ================================================================= *)
(** ** [MTree] 的替代刻画 *)

(** 与 [MList] 类似，在证明中陈述三条复述 [MTree] 定义的引理非常有用。前两条引理对应于
    叶节点与内部节点的折叠/展开规则。 *)

Lemma MTree_Leaf : forall p,
  (MTree Leaf p) = \[p = null].
Proof using. auto. Qed.

Lemma MTree_Node : forall p n T1 T2,
  (MTree (Node n T1 T2) p) =
  \exists p1 p2,
       (p ~~~>`{ item := n; left := p1; right := p2 })
    \* (MTree T1 p1) \* (MTree T2 p2).
Proof using. auto. Qed.

(** 第三条引理按 [p] 是否为空指针进行分类讨论，重新表述 [MTree T p]。这种表述与操作树的
    函数代码中通常执行的分类讨论相匹配。 *)

Lemma MTree_if : forall (p:loc) (T:tree),
      (MTree T p)
  ==> (If p = null
        then \[T = Leaf]
        else \exists n p1 p2 T1 T2, \[T = Node n T1 T2]
             \* (p ~~~>`{ item := n; left := p1; right := p2 })
             \* (MTree T1 p1) \* (MTree T2 p2)).
Proof using.
  intros. destruct T as [|n T1 T2].
  { xchange MTree_Leaf. intros M. case_if. xsimpl*. }
  { xchange MTree_Node. intros p1 p2.
    xchange hrecord_not_null. intros N. case_if. xsimpl*. }
Qed.

(** 此后不再需要展开 [Mtree] 的定义：我们将其设为不透明。 *)

Opaque MTree.

(* ================================================================= *)
(** ** [MTree] 的附加工具 *)

(** 在推理关于树的递归函数时，利用与「直接子树」相关的良基序非常有用。具体而言，
    [tree_sub T1 T] 断言树 [T1] 是树 [T] 的左子树或右子树。使用策略
    [induction_wf IH: tree_sub T] 即可借助该序验证关于树的递归函数。关系 [tree_sub]
    定义如下。 *)

Inductive tree_sub : binary (tree) :=
  | tree_sub_1 : forall n T1 T2,
      tree_sub T1 (Node n T1 T2)
  | tree_sub_2 : forall n T1 T2,
      tree_sub T2 (Node n T1 T2).

Lemma tree_sub_wf : wf tree_sub.
Proof using.
  intros T. induction T; constructor; intros t' H; inversions~ H.
Qed.

#[global] Hint Resolve tree_sub_wf : wf.

(** 为将新的树节点分配为三字段记录体，我们引入操作 [mnode n p1 p2]，其定义与规约如下。 *)

Definition mnode : val :=
  val_new_hrecord_3 item left right.

(** [mnode] 的第一种规约描述记录体的分配。 *)

Lemma triple_mnode : forall n p1 p2,
  triple (mnode n p1 p2)
    \[]
    (funloc p => p ~~~> `{ item := n ; left := p1 ; right := p2 }).
Proof using. intros. apply triple_new_hrecord_3; auto. Qed.

(** 第二种规约由第一种推导而来，断言当提供位于位置 [p1] 和 [p2] 的两棵子树 [T1] 和 [T2]
    时，操作 [mnode n p1 p2] 会在新位置 [p] 构造一棵由 [Mtree [Node n T1 T2] p] 描述的树。
    与第一种规约相比，第二种规约被称为「转移」了两棵子树的所有权。 *)

(** **** 练习： 2 stars，标准，可选 (triple_mnode')

    证明节点分配的规约 [triple_mnode']。由于该规约精化了先前的规约 [triple_mnode]，
    证明应以 [xapp triple_mnode] 开始。 *)

Lemma triple_mnode' : forall T1 T2 n p1 p2,
  triple (mnode n p1 p2)
    (MTree T1 p1 \* MTree T2 p2)
    (funloc p => MTree (Node n T1 T2) p).
Proof using. (* 在这里填写 *) Admitted.

#[global] Hint Resolve triple_mnode' : triple.

(** [] *)

(** 与前面为 [mnil] 所做的类似，我们也可以实现一个返回 [null] 指针的函数 [mleaf]，并用
    [MTree] 为其推导规约。不过，我们将通过接下来的示例展示如何直接使用
    [xchange <- (MTree_Leaf null)]，对操作树的代码中出现的 [null] 进行推理。 *)

(* ================================================================= *)
(** ** 树的深拷贝 *)

(** 操作 [tree_copy] 接收指向可变树的指针 [p]，并返回该树的一个新副本。其定义与列表的
    [mcopy] 函数类似。

OCaml:

    let rec tree_copy p =
      if p = null
        then null
        else mnode p.item (tree_copy p.left) (tree_copy p.right)
*)

Definition tree_copy :=
  <{ fix 'f 'p =>
       let 'b = ('p = null) in
       if 'b then null else (
         let 'n = 'p`.item in
         let 'p1 = 'p`.left in
         let 'p2 = 'p`.right in
         let 'q1 = 'f 'p1 in
         let 'q2 = 'f 'p2 in
         mnode 'n 'q1 'q2
      ) }>.

(** **** 练习： 3 stars，标准，特别有用 (triple_tree_copy)

    证明 [tree_copy] 的规约。提示：你需要使用两次 [xchange <- (MTree_Leaf null)]。 *)

Lemma triple_tree_copy : forall p T,
  triple (tree_copy p)
    (MTree T p)
    (funloc q => (MTree T p) \* (MTree T q)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 计算树中元素之和 *)

(** 操作 [mtreesum] 接收可变树的位置 [p]，返回该树所有节点中存储的整数之和。该实现遍历
    整棵树，并使用一个辅助引用单元维护目前访问过的所有元素之和。

OCaml:

    let rec treeacc c p =
      if p <> null then (
        c := !c + p.item;
        treeacc c p.left;
        treeacc c p.right)

    let mtreesum p =
      let c = ref 0 in
      treeacc c p;
      !c
*)

Definition treeacc : val :=
  <{ fix 'f 'c 'p =>
       let 'b = ('p <> null) in
       if 'b then
         let 'm = ! 'c in
         let 'x = 'p`.item in
         let 'm2 = 'm + 'x in
         'c := 'm2;
         let 'p1 = 'p`.left in
         'f 'c 'p1;
         let 'p2 = 'p`.right in
         'f 'c 'p2
       end }>.

Definition mtreesum : val :=
  <{ fun 'p =>
       let 'c = ref 0 in
       treeacc 'c 'p;
       get_and_free 'c }>.

(** [mtreesum] 的规约使用 Rocq 函数 [treesum] 表达，该函数计算逻辑树中各节点所存元素之和。
    这一操作通过对树递归来定义。 *)

Fixpoint treesum (T:tree) : int :=
  match T with
  | Leaf => 0
  | Node n T1 T2 => n + treesum T1 + treesum T2
  end.

(** **** 练习： 4 stars，标准，可选 (triple_mtreesum)

    证明函数 [mtreesum] 的正确性。提示：首先陈述并证明规约引理 [triple_treeacc]。 *)

(* 在这里填写 *)

Lemma triple_mtreesum : forall T p,
  triple (mtreesum p)
    (MTree T p)
    (fun r => \[r = treesum T] \* (MTree T p)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 带局部状态的计数器函数的验证 *)

(** 本节讨论带有内部可变状态的计数器函数的验证。计数器函数 [f] 每次被调用时都会返回下一个
    整数。具体而言，第一次调用 [f()] 返回 [1]，第二次调用返回 [2]，第三次返回 [3]，依此类推。

    计数器函数可用一个引用单元 [p] 实现，该单元存储计数器上次返回的整数。初始时，单元内容
    为零。每次调用计数器函数时，单元内容加一，并将新值返回给调用者。

    函数 [create_counter] 生成一个新的计数器函数。具体而言，[create_counter()] 返回一个
    独立于任何先前已存在计数器函数的计数器函数 [f]。

OCaml:

    let create_counter () =
       let p = ref 0 in
       (fun () -> (incr p; !p))
*)

Definition create_counter : val :=
  <{ fun 'u =>
       let 'p = ref 0 in
       (fun_ 'u => (incr 'p; !'p)) }>.

(** 本节为计数器函数提供两种规约。第一种规约最为直接，但暴露了引用单元的存在，泄露了
    计数器函数的实现细节。第二种规约更为抽象，使用抽象表示谓词向客户隐藏计数器的内部表示。 *)

(** 先看简单直接的规约。命题 [CounterSpec f p] 断言 [f] 是一个内部状态存储在位置 [p] 的
    引用单元中的计数器函数。因此，在状态 [p ~~> m] 下调用 [f] 会将状态更新为
    [p ~~> (m+1)]，并产生输出值 [m+1]。 *)

Definition CounterSpec (f:val) (p:loc) : Prop :=
  forall m, triple (f ())
                    (p ~~> m)
                    (fun r => \[r = m+1] \* p ~~> (m+1)).

Implicit Type f : val.

(** 函数 [create_counter] 创建一个新计数器。其前置条件为空。其后置条件断言：返回的函数
    [f] 满足 [CounterSpec f p]，且输出状态中对某个存在量化的位置 [p] 包含单元 [p ~~> 0]。 *)

Lemma triple_create_counter :
  triple (create_counter ())
    \[]
    (fun f => \exists p, (p ~~> 0) \* \[CounterSpec f p]).

(** 请注意，上述三元组中的后置条件引用了 [CounterSpec]，而后者本身包含一个三元组。换言之，
    一个三元组嵌套在另一个三元组之中。用专业术语来说，我们利用了三元组的
    【非直谓性|Impredicativity】，这是 Rocq 逻辑中谓词非直谓性的结果。 *)

(** 该证明使用了名为 [xfun] 的新策略，用于推理局部函数定义。此处，[xfun] 为我们提供规约
    [f] 代码的假设 [Hf]。该假设形如：
    [forall v H' Q', (PRE H' CODE B POST Q') -> triple (f v) H' Q']，其中 [B] 表示在实参
    [v] 上实例化后的 [f] 的函数体代码，[H'] 和 [Q'] 表示任意前置与后置条件。利用这一假设，
    用户随后便可通过推理 [f] 的代码来推导关于局部函数 [f] 的三元组，方式与调用 [xwp] 推理
    顶层函数完全相同。 *)
Proof using.
  xwp. xapp. intros p.
  xfun. intros f Hf.
  xsimpl.
  { intros m.
    (* 要推理函数 [f] 的调用，既可显式调用 [apply Hf] 利用 [Hf]，也可调用 [xapp] 自动完成。 *)
    xapp.
    xapp. xapp. xsimpl. auto. }
Qed.

(** 接下来我们介绍更抽象的规约，旨在向客户隐藏用于表示计数器函数内部状态的引用单元。
    为此，我们引入堆谓词 [IsCounter f n]，它将函数 [f]、其当前值 [n] 以及该函数实现所涉及
    的内存状态片段关联起来。这段内存形如 [p ~~> n]（对某个位置 [p]），且满足
    [CounterSpec f p]。 *)

Definition IsCounter (f:val) (n:int) : hprop :=
  \exists p, p ~~> n \* \[CounterSpec f p].

(** 借助 [IsCounter]，我们可以重新表述 [create_counter] 的规约，使其后置条件断言输出函数
    [f] 由堆谓词 [IsCounter f 0] 描述。 *)

Lemma triple_create_counter_abstract :
  triple (create_counter ())
    \[]
    (fun f => IsCounter f 0).
(** 该引理与 [triple_create_counter] 相同，只是后置条件不再显式提及引用单元 [p]。换言之，
    计数器内部使用的引用单元 [p] 的地址对用户隐藏了起来。 *)
Proof using. unfold IsCounter. apply triple_create_counter. Qed.

(** 接下来，我们重新表述调用计数器函数的规约。在满足 [IsCounter f n] 的状态下调用 [f()]，
    将产生满足 [IsCounter f (n+1)] 的状态，并返回 [n+1]。 *)

(** **** 练习： 4 stars，标准，特别有用 (triple_apply_counter_abstract)

    证明计数器函数的抽象规约。你需要用策略 [xtriple] 开始证明，将目标转化为可调用其他
    x-策略的形式；然后使用 [xpull] 从前置条件中提取事实。 *)

Lemma triple_apply_counter_abstract : forall f n,
  triple (f ())
    (IsCounter f n)
    (fun r => \[r = n+1] \* (IsCounter f (n+1))).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Opaque IsCounter.

(** 最后，我们来演示客户如何使用计数器函数。

OCaml:

    let test_counter () =
       let c1 = create_counter () in
       let c2 = create_counter () in
       let n1 = c1() in
       let n2 = c2() in
       let n3 = c1() in
       n2 + n3
*)

Definition test_counter : val :=
  <{ fun 'u =>
       let 'c1 = create_counter () in
       let 'c2 = create_counter () in
       let 'n1 = 'c1 () in
       let 'n2 = 'c2 () in
       let 'n3 = 'c1 () in
       'n2 + 'n3 }>.

(** **** 练习： 2 stars，标准，可选 (triple_test_counter)

    证明操纵抽象计数器的示例函数。在下面的规约中，堆谓词 [\exists H, H] 对应于两个目前
    尚无法释放的计数器。垃圾回收所需的机制将在后续的 [Affine] 中引入。

    提示：使用 [xapp triple_create_counter_abstract] 和
    [xapp triple_apply_counter_abstract] 来调用相应规约。 *)

Lemma triple_test_counter :
  triple (test_counter ())
    \[]
    (fun r => \[r = 3] \* (\exists H, H)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 选读材料 *)

(** 在分离逻辑提出之前，验证高阶函数及其与可变状态的交互是一项极其艰巨的挑战。本章其余部分
    演示如何对指令式高阶程序进行推理。 *)

(* ================================================================= *)
(** ** 高阶重复算子的规约 *)

(** 考虑高阶迭代器 [repeat]：调用 [repeat f n] 会执行 [n] 次调用 [f()]。

OCaml:

    let rec repeat f n =
      if n > 0 then (f(); repeat f (n-1))
*)

Definition repeat : val :=
  <{ fix 'g 'f 'n =>
       let 'b = ('n > 0) in
       if 'b then
         'f ();
         let 'n2 = 'n - 1 in
         'g 'f 'n2
       end }>.

(** 为简便起见，我们暂且假定 [n >= 0]。[repeat n f] 的规约可用名为 [I] 的不变式来表达，
    该不变式描述每两次调用 [f] 之间的状态。我们假定初始状态满足 [I 0]。此外，我们还假定，
    对于从 [0]（含）到 [n]（不含）范围内的每个索引 [i]，调用 [f()] 都能在满足 [I i] 的
    状态下执行，并产生满足 [I (i+1)] 的状态。下面的规约断言：在这两条假设下，经过 [n] 次
    调用 [f()] 后，终止状态满足 [I n]。该规约形如：

      n >= 0 ->
      Hypothesis_on_f ->
      triple (repeat f n)
        (I 0)
        (fun u => I n)

    其中 [Hypothesis_on_f] 是刻画如下规约的命题：

      forall i,
      0 <= i < n ->
      triple (f ())
        (I i)
        (fun u => I (i+1))

    因此，[repeat n f] 的完整规约如下所示。 *)

Lemma triple_repeat : forall (I:int->hprop) (f:val) (n:int),
  n >= 0 ->
  (forall i, 0 <= i < n ->
    triple (f ())
      (I i)
      (fun u => I (i+1))) ->
  triple (repeat f n)
    (I 0)
    (fun u => I n).
Proof using.
  introv Hn Hf.

(** 为确立该规约，我们对更一般的规约执行归纳证明，该一般规约涵盖还剩 [m] 次迭代待执行
    的情况，其中 [m] 为 [0] 到 [n]（均含）之间的任意值：

      forall m, 0 <= m <= n ->
      triple (repeat f m)
        (I (n-m))
        (fun u => I n))

    我们使用 TLC 策略 [cuts]（[cut] 的变体）来表明该一般规约蕴含 [triple_repeat] 的陈述。 *)
  cuts G: (forall m, 0 <= m <= n ->
    triple (repeat f m)
      (I (n-m))
      (fun u => I n)).
  { replace 0 with (n - n). { eapply G. math. } { math. } }
(** 接下来执行归纳证明：在执行过程中，[m] 的值逐步递减至 [0]。 *)
  intros m. induction_wf IH: (downto 0) m. intros Hm.
  xwp. xapp. xif; intros C.
(** 对 [f] 的调用进行推理。 *)
  { xapp. { math. } xapp.
(** 接着对递归调用进行推理。 *)
    xapp. { math. } { math. }
(** 我们需要利用一个算术等式。为此使用 [math_rewrite]，这是一个便捷的 TLC 策略，它断言
    一个由 [math] 策略证明的等式，并立即用该等式调用 [rewrite]。 *)
    math_rewrite ((n - m) + 1 = n - (m - 1)). xsimpl. }
(** 最后，当 [m] 减至零时，检验我们得到了 [I n]。 *)
  { xval. math_rewrite (n - m = n). xsimpl. }
Qed.


(* ================================================================= *)
(** ** 可变列表上迭代器的规约 *)

(** 操作 [miter] 接收函数 [f] 和指向可变列表的指针 [p]，并对该列表中存储的每个元素调用
    [f]。

OCaml:

    let rec miter f p =
      if p <> null then (f p.head; miter f p.tail)
*)

Definition miter : val :=
  <{ fix 'g 'f 'p =>
       let 'b = ('p <> null) in
       if 'b then
         let 'x = 'p`.head in
         'f 'x;
         let 'q = 'p`.tail in
         'g 'f 'q
       end }>.

(** [miter] 的规约结构与上一节中 [repeat] 函数的规约相同，但有两点主要区别。第一，不变式
    不再用从 [0] 到 [n] 的索引 [i] 表达，而是用正在遍历的列表 [L] 的前缀表达，该前缀从
    [nil] 增长到完整列表 [L]。第二，操作 [miter f p] 的前置条件除 [I nil] 外，还需要
    可变列表的描述 [MList L p]。该谓词在后置条件中原样返回，反映了迭代过程不会修改列表
    内容这一事实。 *)

(** **** 练习： 5 stars，标准，特别有用 (triple_miter)

    证明 [triple_miter] 的正确性。 *)

Lemma triple_miter : forall (I:list val->hprop) L (f:val) p,
  (forall x L1 L2, L = L1++x::L2 ->
    triple (f x)
      (I L1)
      (fun u => I (L1++(x::nil)))) ->
  triple (miter f p)
    (MList L p \* I nil)
    (fun u => MList L p \* I L).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 要利用规约 [triple_miter] 推理对 [miter] 的调用，必须提供一个类型为
    [list val -> hprop]（即形如 [fun (K:list val) => ...]）的不变式 [I]。该不变式通常
    无法自动推导，应当描述迭代已遍历列表 [L] 的前缀 [K] 时的状态。具体而言，要推理对
    [miter] 的调用，应使用策略 [xapp (triple_miter (fun K => ...))]。下文给出一个示例。 *)

(* ================================================================= *)
(** ** 使用迭代器计算可变列表的长度 *)

(** 函数 [mlength_using_miter] 通过在可变列表上迭代一个每遇元素就将引用单元加一的函数，
    来计算该可变列表的长度。

OCaml:

    let mlength_using_miter p =
      let c = ref 0 in
      miter (fun x -> incr c) p;
      !c
*)

(** **** 练习： 4 stars，标准，特别有用 (triple_mlength_using_miter)

    证明 [mlength_using_iter] 的正确性。提示：如前所述，使用 [xfun; intros f Hf] 推理
    函数定义，再使用 [xapp] 推理对 [f] 的调用。[xlet] 可用可不用。 *)

Definition mlength_using_miter : val :=
  <{ fun 'p =>
       let 'c = ref 0 in
       let 'f = (fun_ 'x => incr 'c) in
       miter 'f 'p;
       get_and_free 'c }>.

Lemma triple_mlength_using_miter : forall p L,
  triple (mlength_using_miter p)
    (MList L p)
    (fun r => \[r = length L] \* MList L p).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 续延传递风格的阶乘函数 *)

(** 本节与下一节展示涉及【续延|Continuation】的函数示例。作为热身，我们先考察一个不涉及
    任何可变状态的函数。

    函数 [cps_facto_aux n k] 在值 [facto n] 上调用函数 [k]。函数 [cps_facto n] 通过将
    [cps_facto_aux] 应用于恒等函数来计算 [facto n] 的值。

OCaml:

    let rec cps_facto_aux n k =
      if n <= 1
        then k 1
        else cps_facto_aux (n-1) (fun r -> k (n * r))

    let cps_facto n =
      cps_facto_aux n (fun r -> r)
*)

Definition cps_facto_aux : val :=
  <{ fix 'f 'n 'k =>
       let 'b = 'n <= 1 in
       if 'b
         then 'k 1
         else let 'k2 = (fun_ 'r => let 'r2 = 'n * 'r in 'k 'r2) in
              let 'n2 = 'n - 1 in
              'f 'n2 'k2 }>.

Definition cps_facto : val :=
  <{ fun 'n  =>
       let 'k = (fun_ 'r => 'r) in
       cps_facto_aux 'n 'k }>.

Import Facto.

(** **** 练习： 4 stars，标准，可选 (triple_cps_facto_aux)

    验证 [cps_facto_aux]。提示：建立归纳时使用常规模式 [induction_wf IH: (downto 0) n]。
    推理函数定义时使用 [xfun]。推理递归调用时，你需要利用归纳假设 [IH]，它对类型为
    [int->int] 的函数 [F] 进行全称量化。为此，可使用语法 [xapp (>> IH (fun a => ..))]，
    所提供的函数应当描述代码中续延 [k2] 的行为。数学推理部分沿用 [factorec] 证明中的模式，
    应用策略 [rewrite facto_init] 和 [rewrite (@facto_step n)]。 *)

Lemma triple_cps_facto_aux : forall (n:int) (k:val) (F:int->int),
  n >= 0 ->
  (forall (a:int), triple (k a) \[] (fun r => \[r = F a])) ->
  triple (cps_facto_aux n k)
    \[]
    (fun r => \[r = F (facto n)]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (triple_cps_facto)

    验证 [cps_facto]。提示：使用语法 [xapp (>> triple_cps_append_aux F)] 提供描述恒等续延
    行为的函数 [F]。 *)

Lemma triple_cps_facto : forall n,
  n >= 0 ->
  triple (cps_facto n)
    \[]
    (fun r => \[r = facto n]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 续延传递风格的原地拼接函数 *)

(** 本节展示一个涉及续延的函数验证示例。函数 [cps_append] 与前面介绍的函数 [append] 类似，
    同样执行两个列表的原地拼接。主要区别在于，它借助一个【续延传递风格|Continuation-Passing Style】
    （CPS）的辅助递归函数来实现。

    [cps_append p1 p2] 的接口也略有不同：该操作返回指向拼接结果表头的指针 [p3]。通常情况
    下 [p3] 等于 [p1]，但若 [p1] 为空指针（即第一个列表为空），则 [p3] 等于 [p2]。

    [cps_append] 的代码涉及辅助函数 [cps_append_aux p1 p2 k]，它在位于 [p1] 和 [p2] 的
    两列表拼接结果上调用续延函数 [k]。由于递归调用在续延中构造，其代码初看颇令人费解，
    需要画张好图并花上几分钟才能理清其工作原理。

OCaml:

    let rec cps_append_aux p1 p2 k =
      if p1 == null
        then k p2
        else cps_append_aux p1.tail p2 (fun r => (p1.tail <- r); k p1)

    let cps_append p1 p2 =
      cps_append_aux p1 p2 (fun r => r)
*)

Definition cps_append_aux : val :=
  <{ fix 'f 'p1 'p2 'k =>
       let 'b = ('p1 = null) in
       if 'b
         then 'k 'p2
         else
           let 'q1 = 'p1`.tail in
           let 'k2 = (fun_ 'r => ('p1`.tail := 'r; 'k 'p1)) in
           'f 'q1 'p2 'k2 }>.

Definition cps_append : val :=
  <{ fun 'p1 'p2 =>
      let 'f = (fun_ 'r => 'r) in
      cps_append_aux 'p1 'p2 'f }>.

(** 目标是为 [cps_append] 确立如下规约：

  Lemma triple_cps_append : forall (L1 L2:list val) (p1 p2:loc),
    triple (cps_append p1 p2)
      (MList L1 p1 \* MList L2 p2)
      (funloc p3 => MList (L1++L2) p3).

   若你有兴趣挑战一道六星习题，不妨先不往下看，直接尝试证明上述规约。若你只想做一道五星
   习题，则可以继续阅读。 *)

(** **** 练习： 5 stars，标准，可选 (triple_cps_append_aux)

    [cps_append_aux] 的规约包含一条描述续延 [k] 行为的假设。对于该函数乃至更一般的 CPS
    形式代码，我们不易直接利用框架性质，因此需要显式量化一个堆谓词 [H] 来描述「状态的其余
    部分」。请证明该规约。提示：可以使用语法 [xapp (>> IH H')] 将归纳假设 [IH] 实例化到
    特定的堆谓词 [H'] 上。 *)

Lemma triple_cps_append_aux : forall H Q (L1 L2:list val) (p1 p2:loc) (k:val),
  (forall (p3:loc), triple (k p3) (MList (L1 ++ L2) p3 \* H) Q) ->
  triple (cps_append_aux p1 p2 k)
    (MList L1 p1 \* MList L2 p2 \* H)
    Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (triple_cps_append)

    验证 [cps_append]。提示：使用语法 [@triple_cps_append_aux H' Q'] 将辅助函数的规约
    特化到具体的前置条件与后置条件。 *)

Lemma triple_cps_append : forall (L1 L2:list val) (p1 p2:loc),
  triple (cps_append p1 p2)
    (MList L1 p1 \* MList L2 p2)
    (funloc p3 => MList (L1++L2) p3).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 历史注记 *)

(** 列表的表示谓词最早出现于分离逻辑的奠基性文献中：Reynolds 1999 年夏天的讲义（次年夏天
    更新，[Reynolds 2000] (in Bib.v)），以及 [O’Hearn, Reynolds, and Yang 2001] (in Bib.v) 的论文。
    函数 [cps_append] 由 Reynolds 在其文章中作为一道开放验证挑战提出。Zhaozhong Ni 与
    Zhong Shao 提出了 XCAP 框架，这是首个支持对嵌入式代码指针进行推理的框架
    [Ni, Shao 2006] (in Bib.v)。他们针对一段 23 行汇编程序的证明长达 1500 余行 Rocq 代码。
    随后，Charguéraud 为 [cps_append] 函数的高级语言实现给出了简洁证明，实质上等价于
    上文展示的形式化 [Charguéraud 2011] (in Bib.v)。

    高阶迭代器的规约需要【高阶分离逻辑|Higher-Order Separation Logic】。由于我们所使用的
    分离逻辑嵌入在 Rocq 的高阶逻辑之中，它天生就是高阶的。关于高阶程序之高阶分离逻辑历史
    的更多信息，参见 [Preface] 中链接的配套课程讲义。 *)

(* 2026-12-11 18:05 *)
