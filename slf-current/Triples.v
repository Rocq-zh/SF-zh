(** * Triples: 结构推理规则 *)

Set Implicit Arguments.

(** 文件 [LibSepReference.v] 中的定义与 [Hprop.v] 和 [Himpl.v] 基本相同，但有一个关键
    区别：[LibSepReference] 将【分离逻辑|Separation Logic】算子的定义设为不透明。本章及
    后续各章都将导入 [LibSepReference.v]，而非 [Hprop.v] 和 [Himpl.v]。

    因此，我们无法再展开 [hstar]、[hpure] 等算子的定义。进行推理时，必须改用引入和消去引理，
    例如 [hstar_intro] 和 [hstar_elim]。这些引理强制保持抽象，确保证明不依赖于构造
    分离逻辑时所选的具体定义。例如，证明不应依赖于 [\[P]] 在内部是实现为
    [fun h => h = empty /\ P] 还是 [\exists (p:P), \[]]。 *)

From SLF Require Export LibSepReference.
From SLF Require Basic.

(* ################################################################# *)
(** * 初读 *)

(** 在第 [Hprop] 章中，我们形式化了类型为 [hprop] 的【堆谓词|Heap Predicate】及其
    若干算子：[\[]]、[\[P]]、[p ~~> v]、[H1 \* H2]、[Q1 \*+ H2] 和 [\exists x, H]。
    在第 [Himpl] 章中，我们形式化了堆【蕴含式|Entailment】关系 [H1 ==> H2] 与
    [Q1 ===> Q2]。本章与下一章的目标是形式化三元组（写作 [triple t H Q]）的定义，以及
    分离逻辑的推理规则。

    更具体地说，本章聚焦于三元组的定义及「【结构规则|Structural Rules】」的证明，这些规则
    对于实现 [xpull] 和 [xapp] 等策略尤为关键。结构规则包括处于分离逻辑核心地位的
    「【框架规则|Frame Rule】」，以及与【霍尔逻辑|Hoare Logic】中陈述类似的
    「【后果规则|Rule of Consequence】」和两条「【提取规则|Extraction Rule】」。
    与项构造子相关的推理规则将在下一章（[Rules]）中讨论。

    本章首先形式化示例编程语言的语法与语义。该语义采用大步语义的一种变体进行公理化，称为
    「【全大步语义|Omni-Big-Step Semantics】」。这种表述方式非常适合刻画非确定性编程语言
    中的安全性与停机性。在本章接近尾声时，我们将说明如何把全大步语义与标准的小步语义形式化
    地关联起来。 *)

(** 本章会使用若干额外的 TLC 策略，使证明更加简洁。回顾第 [Himpl] 章中的 [applys]，
    它是 [eapply] 的增强版：接受一个引理或假设作为参数，后跟数量可变的参数，并按首次匹配
    原则将其填入引理。例如，[applys L x y] 等价于带有适当数量下划线的
    [eapply (L _ _ .. _ x _ _ .. _ _ y _ _ ..)]。

    类似地，策略 [lets]、[forwards] 和 [specializes] 可用于实例化引理或已有假设：

    - [lets H: L x y] 引入名为 [H] 的假设，其陈述为引理 [L] 在参数 [x] 和 [y] 上的特化。
      它等价于带有适当数量下划线的 [generalize (L _ _ .. _ x _ _ .. _ _ y); intros H]。
    - [forwards H: L x y] 与 [lets] 非常相似，区别在于它会尝试实例化 [L] 的所有参数。
      它等价于 [generalize (L _ _ .. _ x _ _ .. _ _ y _ _ .. _ _); intros H]。
    - [specializes H x y] 就地特化已有假设 [H]。它等价于
      [lets H2: H x y; clear H; rename H2 into H]。

    读者会在证明和参考解答中多次看到这些策略，但完成习题并不强制要求使用它们。 *)

(* ================================================================= *)
(** ** 编程语言的形式化语法 *)

(** 下面我们展示该编程语言语法的形式化定义。这部分内容对应于 [LibSepReference] 文件中的
    很大一部分。在本文后半段，我们将直接引用 [LibSepReference] 中的定义，以免复制粘贴
    分离逻辑算子的全部构造，因为这些构造依赖于 [heap] 类型，进而依赖于程序值的 [val] 类型。
    因此，我们将下方展示的语法定义封装在一个模块中。 *)

Module Syntax.

(* ----------------------------------------------------------------- *)
(** *** 值与项 *)

(** 示例编程语言的语法通过【抽象语法树|Abstract Syntax Tree】来描述。这种表述区分了
    闭值（即内部不含【自由变量|Free Variables】的值）与项，从而简化了替换函数的定义与
    求值。由于值始终是闭合的，替换函数从不需要深入值的内部进行遍历。

    值的文法包含单元值、布尔值、整数、位置、函数、递归函数及原始操作。例如，[val_int 3]
    表示整数值 [3]，[val_fun x t] 表示函数 [fun x => t]，而 [val_fix f x t] 表示函数
    [fix f x => t]（在 OCaml 语法中写作 [let rec f x = t in f]）。

    为简洁起见，我们只包含少数几个原始操作：用于操作可变状态的 [val_ref]、[val_get]、
    [val_set] 和 [val_free]；用于演示简单算术运算的 [val_add]；用于演示偏操作的
    [val_div]；以及用于演示非确定性的 [val_rand]。 *)

Inductive val : Type :=
  | val_unit : val
  | val_bool : bool -> val
  | val_int : int -> val
  | val_loc : loc -> val
  | val_fun : var -> trm -> val
  | val_fix : var -> var -> trm -> val
  | val_ref : val
  | val_get : val
  | val_set : val
  | val_free : val
  | val_add : val
  | val_div : val
  | val_rand : val

(** 项的文法包含值、变量、函数定义、递归函数定义、函数应用、顺序执行、let 绑定以及条件
    表达式。 *)

with trm : Type :=
  | trm_val : val -> trm
  | trm_var : var -> trm
  | trm_fun : var -> trm -> trm
  | trm_fix : var -> var -> trm -> trm
  | trm_app : trm -> trm -> trm
  | trm_seq : trm -> trm -> trm
  | trm_let : var -> trm -> trm -> trm
  | trm_if : trm -> trm -> trm -> trm.

(** 请注意，[trm_fun] 和 [trm_fix] 表示可能含有自由变量的函数，而 [val_fun] 和
    [val_fix] 表示闭值。具体而言，在项 [trm_fun x t] 中，[t] 可以引用变量 [x] 或其他
    自由变量；相反，在项 [val_fun x t] 中，[t] 唯一允许出现的自由变量是 [x]。

    下文我们将看到相应的求值规则，它们断言 [trm_fun x t] 在空语境下归约为
    [val_fun x t]，同样地，[trm_fix f x t] 在空语境下归约为 [val_fix f x t]。

    从高层来看，项 [val_fun x t] 可视为附带了「[trm_fun x t] 是闭项」这一证明的
    [trm_fun x t]。因此，我们采用的语法本身就内嵌了「值是闭合的证明」。得益于这种表述，
    稍后介绍的替换函数 [subst] 无需递归遍历值，我们也不必显式处理特定项是否闭合的证明。 *)

(** 多参数函数编码为嵌套函数（即柯里化函数）。例如，[Basic] 和 [Repr] 章节中用于定义
    顶层函数的语法 [fun x1 x2 x3 => t] 编码为
    [val_fun x1 (trm_fun x2 (trm_fun x3 t))]。可以看到，最外层构造子断言整个函数是一个
    闭值，而内层函数则是项。特别是，[t] 可以引用 [x1] 和 [x2]，它们对于项 [trm_fun x3 t]
    而言是自由变量。

    类似地，闭合的递归函数 [fix f x1 x2 x3 => t] 编码为
    [val_fix f x1 (trm_fun x2 (trm_fun x3 t))]。此处只有最外层函数是递归（且闭合）的。

    在本课程其余部分中，我们将专注于单参数函数。多元函数的处理将在后续待发布的章节中讨论。 *)

(* ----------------------------------------------------------------- *)
(** *** 状态 *)

(** 我们所考虑的语言是【指令式|Imperative】的，带有用于操作状态的原始函数。因此，
    求值规则的陈述涉及内存状态。 *)

(** 回顾第 [Hprop] 章，状态表示为从位置到值的【有限映射|Finite Mapping】，其类型为
    [fmap]。有限映射的具体构造细节见文件 [LibSepFmap.v]。（其构造利用依值二元组来实现
    有限映射类型，超出本课程范围。） *)

Definition heap : Type := fmap loc val.

(** 出于与有限映射内部表示相关的技术原因，为了支持读取状态，我们需要证明值的文法是非空的。
    这一性质由如下命令确立，其细节与理解本章其余内容无关。 *)

Global Instance Inhab_val : Inhab val.
Proof using. apply (Inhab_of_val val_unit). Qed.

(* ----------------------------------------------------------------- *)
(** *** 替换 *)

(** 程序函数的求值语义借助【替换|Substitution】函数 [subst y w t] 来描述，该函数将项
    [t] 中变量 [y] 的所有出现替换为值 [w]。

    由于我们的语言只考虑闭值，替换函数在值上始终是恒等函数。换言之，我们定义
    [subst y w (trm_val v) = (trm_val v)]。

    当替换遇到变量时，需要对两个变量进行比较。为此，它借助比较函数 [var_eq x y]，该函数
    返回一个布尔值，指示 [x] 与 [y] 是否表示同一变量。 *)

(** 本小节其余部分给出替换函数 [subst] 的实现。该操作以结构递归的方式遍历所有其他语言
    构造子，并在经过绑定器时注意避免「变量捕获」：[subst y w t] 不会递归进入绑定名等于
    [y] 的绑定器作用域。例如，[subst y w (trm_let x t1 t2)] 的结果是
    [trm_let x (subst y w t1) (if var_eq x y then t2 else (subst y w t2))]。

    [subst] 定义中出现的辅助函数 [if_y_eq] 用于提取防止变量捕获所需的公共比较逻辑。 *)

Fixpoint subst (y:var) (w:val) (t:trm) : trm :=
  let aux t := subst y w t in
  let if_y_eq x t1 t2 := if var_eq x y then t1 else t2 in
  match t with
  | trm_val v => trm_val v
  | trm_var x => if_y_eq x (trm_val w) t
  | trm_fun x t1 => trm_fun x (if_y_eq x t1 (aux t1))
  | trm_fix f x t1 => trm_fix f x (if_y_eq f t1 (if_y_eq x t1 (aux t1)))
  | trm_app t1 t2 => trm_app (aux t1) (aux t2)
  | trm_seq t1 t2 => trm_seq  (aux t1) (aux t2)
  | trm_let x t1 t2 => trm_let x (aux t1) (if_y_eq x t2 (aux t2))
  | trm_if t0 t1 t2 => trm_if (aux t0) (aux t1) (aux t2)
  end.

(* ----------------------------------------------------------------- *)
(** *** 隐式类型与强制转换 *)

(** 为提高下文求值规则的可读性，我们利用 Rocq 的【隐式类型|Implicit Types】与
    【强制转换|Coercions】。

    首先给出若干 [Implicit Types] 声明。例如，第一条命令表示名称以字母 'b' 开头的变量
    默认具有 [bool] 类型。 *)

Implicit Types b : bool.
Implicit Types v r : val.
Implicit Types t : trm.

(** 接下来给出一组强制转换。强制转换对应隐式函数调用，旨在使陈述更加简洁。例如，[val_loc]
    声明为强制转换，使得在期望 [val] 类型表达式之处，类型为 [loc] 的位置 [p] 可直接视作
    值 [val_loc p]。类似地，布尔值 [b] 可视作值 [val_bool b]，整数 [n] 可视作值
    [val_int n]。 *)

Coercion val_loc : loc >-> val.
Coercion val_bool : bool >-> val.
Coercion val_int : Z >-> val.

(** 构造子 [trm_val] 也声明为强制转换。因此，在期望项的位置，我们只需写 [v] 而无需写
    [trm_val v]。 *)

Coercion trm_val : val >-> trm.

(** 构造子 [trm_app] 声明为「Funclass」强制转换。这一巧妙机制使我们能用 [t1 t2] 简写
    [trm_app t1 t2]。将 [trm_app] 关联为 [trm] 类型的「Funclass」强制转换，意味着若
    类型为 [trm] 的项 [t1] 像函数一样被应用到某个实参，则 [t1] 会被解释为 [trm_app t1]。 *)

Coercion trm_app : trm >-> Funclass.

(** [trm_app] 的「Funclass」强制转换可以迭代使用。表达式 [t1 t2 t3] 会被 Rocq 解析为
    [(t1 t2) t3]。第一次应用 [t1 t2] 被解释为 [trm_app t1 t2]；该表达式本身类型为
    [trm]，再应用到 [t3] 上，因此 [t1 t2 t3] 被解释为 [trm_app (trm_app t1 t2) t3]。 *)

(* ----------------------------------------------------------------- *)
(** *** 从 LibSepReference 加载定义 *)

(** 如前所述，后续证明并非基于上述定义，而是基于 [LibSepReference.v] 中的定义。

    具体来说，我们关闭模块 [Syntax] 的作用域，重新进入 [LibSepReference] 中定义的作用域。 *)

End Syntax.

Implicit Types f : var.
Implicit Types b : bool.
Implicit Types p : loc.
Implicit Types n : int.
Implicit Types v w r : val.
Implicit Types t : trm.
Implicit Types h s : heap.
Implicit Types H : hprop.

(* ================================================================= *)
(** ** 编程语言的形式化语义 *)

(* ----------------------------------------------------------------- *)
(** *** 标准大步语义 *)

(** 现在我们可以给出该语言的形式化语义。首先介绍大步求值判断，写作 [big s t s' v]。
    该判断断言：从状态 [s] 出发，项 [t] 的求值会终止于状态 [s']，并产生输出值 [v]。

    为简化起见，我们假定项处于「【A-正规形式|A-Normal Form】」：函数应用和条件表达式的
    实参仅限于变量与值。这一要求并不限制表达能力，却能简化求值规则的陈述。

    例如，若源程序包含条件表达式 [trm_if t0 t1 t2]，则要求 [t0] 要么是变量，要么是值。
    这并非实质性限制，因为 [trm_if t0 t1 t2] 总能编码为
    [let x = t0 in if x then t1 else t2]。

    大步判断的归纳定义如下。按约定，我们用 [s] 表示完整的内存状态，用 [h] 表示可能对应
    完整状态某一子集的部分状态。 *)

Inductive big : heap -> trm -> heap -> val -> Prop :=

(** 1. 值与函数定义的 [big] 规则。

      值求值为自身。项函数求值为值函数，递归函数亦然。 *)

  | big_val : forall s v,
      big s (trm_val v) s v
  | big_fun : forall s x t1,
      big s (trm_fun x t1) s (val_fun x t1)
  | big_fix : forall s f x t1,
      big s (trm_fix f x t1) s (val_fix f x t1)

(** 2. 函数应用的 [big] 规则。

     beta 归约规则断言 [(val_fun x t1) v2] 与 [subst x v2 t1] 求值结果相同。类似地，
     [(val_fix f x t1) v2] 求值结果与 [subst x v2 (subst f v1 t1)] 相同，其中 [v1]
     表示该递归函数本身，即 [val_fix f x t1]。 *)

  | big_app_fun : forall s1 s2 v1 v2 x t1 v,
      v1 = val_fun x t1 ->
      big s1 (subst x v2 t1) s2 v ->
      big s1 (trm_app v1 v2) s2 v
  | big_app_fix : forall s1 s2 v1 v2 f x t1 v,
      v1 = val_fix f x t1 ->
      big s1 (subst x v2 (subst f v1 t1)) s2 v ->
      big s1 (trm_app v1 v2) s2 v

(** 3. 结构构造子的 [big] 规则。

      顺序表达式 [trm_seq t1 t2] 先求值 [t1]，将状态从 [s1] 变为 [s2]，然后丢弃 [t1]
      的结果并求值 [t2]，将状态从 [s2] 变为 [s3]。

      let 绑定 [trm_let x t1 t2] 与之类似，只是会将 [t2] 中的变量 [x] 替换为 [t1]
      的求值结果。 *)

  | big_seq : forall s1 s2 s3 t1 t2 v1 v,
      big s1 t1 s2 v1 ->
      big s2 t2 s3 v ->
      big s1 (trm_seq t1 t2) s3 v
  | big_let : forall s1 s2 s3 x t1 t2 v1 r,
      big s1 t1 s2 v1 ->
      big s2 (subst x v1 t2) s3 r ->
      big s1 (trm_let x t1 t2) s3 r

(** 4. 条件表达式的 [big] 规则。

      源程序中的条件表达式假定形如 [if t0 then t1 else t2]，其中 [t0] 为变量或值。
      若 [t0] 是变量，则在其到达求值位置时必已被替换为值。因此，求值规则只需考虑
      [if v0 then t1 else t2] 的形式。值 [v0] 必须是布尔值，否则求值将【卡住|Stuck】。

      项 [trm_if (val_bool true) t1 t2] 的行为与 [t1] 相同，而
      [trm_if (val_bool false) t1 t2] 的行为与 [t2] 相同。借助 Rocq 的「if」构造子，
      我们可以用一条规则统一描述这两种情况。 *)

  | big_if : forall s1 s2 b v t1 t2,
      big s1 (if b then t1 else t2) s2 v ->
      big s1 (trm_if (val_bool b) t1 t2) s2 v

(** 5. 无状态原始操作的 [big] 规则。

      出于类似原因，原始函数应用的行为也只需针对值为实参的情况进行描述。

      算术运算要求整数实参。[val_int n1] 与 [val_int n2] 相加产生 [val_int (n1 + n2)]。

      在相同实参下，除法运算在假定除数 [n2] 非零的前提下产生商 [n1 / n2]。换言之，若程序
      执行除以零操作，则无法满足 [big] 判断。

      随机数生成器 [val_rand n] 产生范围在 [0]（含）到 [n]（不含）之间的整数 [n1]。 *)

  | big_add : forall s n1 n2,
      big s (val_add (val_int n1) (val_int n2)) s (val_int (n1 + n2))
  | big_div : forall s n1 n2,
      n2 <> 0 ->
      big s (val_div (val_int n1) (val_int n2)) s (val_int (Z.quot n1 n2))
  | big_rand : forall s n n1,
      0 <= n1 < n ->
      big s (val_rand (val_int n)) s (val_int n1)

(** 6. 内存原始操作的 [big] 规则。

      项 [val_ref v] 分配一个内容为 [v] 的新单元，并返回该新单元的位置 [p]。该位置此前
      不得位于【存储|Store】 [s] 的定义域中。

      项 [val_get (val_loc p)] 读取存储 [s] 中位置 [p] 处的值。该位置必须在存储中绑定了
      某个值，否则求值会卡住。

      项 [val_set (val_loc p) v] 在假定位置 [p] 已绑定于存储 [s] 的前提下更新该位置的
      值。该操作修改存储并返回单元值。

      项 [val_free (val_loc p)] 释放位置 [p] 处的单元。 *)

  | big_ref : forall s v p,
      ~ Fmap.indom s p ->
      big s (val_ref v) (Fmap.update s p v) (val_loc p)
  | big_get : forall s p,
      Fmap.indom s p ->
      big s (val_get (val_loc p)) s (Fmap.read s p)
  | big_set : forall s p v,
      Fmap.indom s p ->
      big s (val_set (val_loc p) v) (Fmap.update s p v) val_unit
  | big_free : forall s p,
      Fmap.indom s p ->
      big s (val_free (val_loc p)) (Fmap.remove s p) val_unit.

(* ----------------------------------------------------------------- *)
(** *** 全大步语义 *)

(** 形如 [triple t H Q] 的三元组旨在刻画这样一条性质：对于任意满足【前置条件|Precondition】
    [H] 的输入状态 [s]，从初始配置 [(s,t)] 出发的任何可能程序执行都会终止，并到达满足
    【后置条件|Postcondition】 [Q] 的最终配置。

    然而，标准大步判断 [big s t s' v] 只描述了【某一条】可能的执行。借助该判断，我们
    可以刻画「若某条特定执行终止，则其到达满足 [Q] 的最终配置」这一性质，却无法刻画
    「所有可能的执行都终止」。

    全大步判断是标准大步判断的推广，能够刻画所有可能执行的性质。该判断形如 [eval s t Q]，
    其中 [Q] 表示一组最终配置。它刻画了从配置 [(s,t)] 出发的所有可能执行都安全终止，
    并到达集合 [Q] 中的某个最终配置。我们可以将 [Q] 看作由值与状态构成的二元组集合，
    等价地，也可以将 [Q] 看作类型为 [val->heap->Prop] 的后置条件。 *)

Implicit Types Q : val->heap->Prop.

(** 下方的归纳定义给出了全大步判断 [eval s t Q]，其中 [Q] 是后置条件。从标准大步语义到
    全大步语义的推广遵循一个规整的模式，逐条阅读下列规则时便会一目了然。 *)
Inductive eval : heap -> trm -> (val->heap->Prop) -> Prop :=

(** 1. 值与函数定义的 [eval] 规则。

      判断 [eval s v Q] 断言状态 [s] 中的值 [v] 满足后置条件 [Q]。因此，导出该判断的
      前提就是 [Q v s] 必须成立。 *)

  | eval_val : forall s v Q,
      Q v s ->
      eval s (trm_val v) Q
  | eval_fun : forall s x t1 Q,
      Q (val_fun x t1) s ->
      eval s (trm_fun x t1) Q
  | eval_fix : forall s f x t1 Q,
      Q (val_fix f x t1) s ->
      eval s (trm_fix f x t1) Q

(** 2. 函数应用的 [eval] 规则。

     考虑形如 [val_fun x t1] 的函数 [v1]。只要替换后的项 [subst x v2 t1] 终止并满足
     后置条件 [Q]，项 [trm_app v1 v2] 就终止并满足后置条件 [Q]。因此，要证明
     [eval s1 (trm_app v1 v2) Q]，我们必须确立 [eval s1 (subst x v2 t1) Q]。 *)

  | eval_app_fun : forall s1 v1 v2 x t1 Q,
      v1 = val_fun x t1 ->
      eval s1 (subst x v2 t1) Q ->
      eval s1 (trm_app v1 v2) Q
  | eval_app_fix : forall s v1 v2 f x t1 Q,
      v1 = val_fix f x t1 ->
      eval s (subst x v2 (subst f v1 t1)) Q ->
      eval s (trm_app v1 v2) Q

(** 3. 顺序执行的 [eval] 规则。

      考虑状态 [s] 中的顺序表达式 [trm_seq t1 t2]。该配置终止并满足后置条件 [Q] 需要
      什么条件？首先，[t1] 在 [s] 中的求值必须终止。设 [Q1] 为 [(s,t1)] 所有可能执行
      结果的（过近似）集合。那么，要证明顺序表达式 [trm_seq t1 t2] 终止于 [Q]，我们需要
      表明：对于满足 [Q1] 的任意中间状态 [s2]，[t2] 的求值都终止并满足后置条件 [Q]。

      let 绑定的情况类似，只是多了一步替换。 *)

  | eval_seq : forall Q1 s t1 t2 Q,
      eval s t1 Q1 ->
      (forall v1 s2, Q1 v1 s2 -> eval s2 t2 Q) ->
      eval s (trm_seq t1 t2) Q
  | eval_let : forall Q1 s x t1 t2 Q,
      eval s t1 Q1 ->
      (forall v1 s2, Q1 v1 s2 -> eval s2 (subst x v1 t2) Q) ->
      eval s (trm_let x t1 t2) Q

(** 4. 条件表达式的 [eval] 规则。

      当 [b] 为 [true] 时，项 [(trm_if (val_bool b) t1 t2)] 的行为与 [t1] 相同；当
      [b] 为 [false] 时，其行为与 [t2] 相同。 *)

  | eval_if : forall s (b:bool) t1 t2 Q,
      eval s (if b then t1 else t2) Q ->
      eval s (trm_if (val_bool b) t1 t2) Q

(** 5. 无状态原始操作的 [eval] 规则。

    判断 [eval s (val_add n1 n2) Q] 断言由状态 [s] 与加法运算产生的值 [n1+n2] 构成的
    二元组满足后置条件 [Q]。因此，前提为 [Q (val_int (n1 + n2)) s]。

    非确定性构造则更有趣。规则 [eval_rand] 给出了在状态 [s] 中求值 [val_rand n] 并产生
    满足 [Q] 的输出所需的条件。该规则的第一个前提要求 [n > 0]。第二个前提要求，对于
    [val_rand n] 可能求值得到的任意值 [n1]（即满足 [0 <= n1 < n]），由 [n1] 与 [s]
    构成的配置都满足后置条件 [Q]。形式化写作：[forall n1, (0 <= n1 < n) -> (Q n1 s)]。 *)

  | eval_add : forall s n1 n2 Q,
      Q (val_int (n1 + n2)) s ->
      eval s (val_add (val_int n1) (val_int n2)) Q
  | eval_div : forall s n1 n2 Q,
      n2 <> 0 ->
      Q (val_int (Z.quot n1 n2)) s ->
      eval s (val_div (val_int n1) (val_int n2)) Q
  | eval_rand : forall s n Q,
      n > 0 ->
      (forall n1, 0 <= n1 < n -> Q n1 s) ->
      eval s (val_rand (val_int n)) Q

(** 6. 内存原始操作的 [eval] 规则。

    这里最有趣的情况是内存分配，它是非确定性的。为了使 [val_ref v] 在状态 [s] 中求值
    后产生属于 [Q] 的配置，我们要求：对于相对于状态 [s]「新鲜」的任意位置 [p]，由 [p]
    与「在 [s] 中扩充了从 [p] 到 [v] 的绑定所得状态」构成的二元组都满足 [Q]。 *)

  | eval_ref : forall s v Q,
      (forall p, ~ Fmap.indom s p ->
          Q (val_loc p) (Fmap.update s p v)) ->
      eval s (val_ref v) Q
  | eval_get : forall s p Q,
      Fmap.indom s p ->
      Q (Fmap.read s p) s ->
      eval s (val_get (val_loc p)) Q
  | eval_set : forall s p v Q,
      Fmap.indom s p ->
      Q val_unit (Fmap.update s p v) ->
      eval s (val_set (val_loc p) v) Q
  | eval_free : forall s p Q,
      Fmap.indom s p ->
      Q val_unit (Fmap.remove s p) ->
      eval s (val_free (val_loc p)) Q.

(** 请注意，在给定 [eval s t Q] 时，[Q] 并 *不* 必然是从 [(s,t)] 可达的精确配置集合，
    而可以是该集合的一个【过近似|Overapproximation】。若试图构造一个将 [(s,t)] 与其
    【精确】可达配置集合关联起来的归纳定义，则会引入不必要的复杂性。

    另请注意，若 [(s,t)] 存在一条或多条运行出错的执行（即到达卡住的配置），则
    [eval s t Q] 不会成立。为理解其原因，考虑程序 [let n = rand 10 in (f n)]。对该程序
    应用规则 [eval_let] 时，与 [rand 10] 关联的后置条件 [Q1] 必须包含区间 [0..9] 内的
    所有整数。规则 [eval_let] 的第二个前提形如
    [forall v1 s2, Q1 v1 s2 -> eval s2 (subst x v1 t2) Q]。在我们的具体示例中，该前提
    断言：对于 [Q1] 中的任意结果（包含 [0..9] 内的所有整数 [n]），项 [f n] 都必须终止。 *)

(* ================================================================= *)
(** ** 三元组的定义 *)

(** 现在我们来到整门课程中最重要的定义！ *)

(** 三元组 [triple t H Q] 断言：对于满足前置条件 [H] 的任意输入状态 [s]，[(s,t)] 的
    任何可能执行都会终止，并到达满足后置条件 [Q] 的最终配置。借助全大步语义，该陈述可
    形式化定义如下。 *)

Definition triple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
  forall s, H s -> eval s t Q.

(** 由于谓词 [eval s t Q] 刻画了停机性，基于它构建的谓词 [triple t H Q] 同样刻画了
    停机性，从而得到「【完全正确性|Total Correctness】」三元组。若我们将谓词 [eval]
    定义为 [CoInductive] 而非 [Inductive]，则会允许无限执行。

    使用这种余归纳定义的 [eval]，我们将得到「【部分正确性|Partial Correctness】」三元组。
    这种部分正确性三元组仍然刻画了「任何可能执行都不会卡住」的性质：每条可能的执行要么
    安全终止并产生满足后置条件的结果，要么发散。 *)

(** 在程序逻辑的发展历程中，大多数研究都集中于「部分正确性」逻辑。取决于具体设定，刻画
    「完全正确性」往往要困难得多。尤其是当考虑非确定性小步语义，特别是面向并发程序时，
    如何处理停机性并非显而易见。但只要我们关注的是顺序程序（即不涉及并发），全大步语义
    就能大大简化对非确定性停机性的推理。 *)

(* ================================================================= *)
(** ** 结构规则 *)

(** 既然已经定义了三元组，我们便可以陈述并证明分离逻辑的推理规则。本章聚焦于结构规则，
    其他规则将在下一章介绍。我们先给出这些规则的陈述，随后再给出其证明。 *)

Module StructuralRules.

(** 框架规则断言，可以将任意堆谓词同时添加到任意三元组的前置条件与后置条件中。 *)

Parameter triple_frame : forall t H Q H',
  triple t H Q ->
  triple t (H \* H') (Q \*+ H').

(** 与霍尔逻辑中一样，后果规则断言：若加强三元组的前置条件或减弱其后置条件，
    三元组的成立性得以保持。 *)

Parameter triple_conseq : forall t H' Q' H Q,
  triple t H' Q' ->
  H ==> H' ->
  Q' ===> Q ->
  triple t H Q.

(** 「纯事实提取规则」断言：形如 [triple t (\[P] \* H) Q] 的判断可由
    [P -> triple t H Q] 导出。这条结构规则刻画了从三元组前置条件中提取纯事实的过程，
    类似于蕴含式上的 [himpl_hstar_hpure_l]。 *)

Parameter triple_hpure : forall t (P:Prop) H Q,
  (P -> triple t H Q) ->
  triple t (\[P] \* H) Q.

(** 「存在量词提取规则」断言：形如 [triple t (\exists x, J x) Q] 的判断可由
    [forall x, triple t (J x) Q] 导出。同样地，这条规则对应于蕴含式上的规则
    [himpl_hexists_l]。 *)

Parameter triple_hexists : forall t (A:Type) (J:A->hprop) Q,
  (forall x, triple t (J x) Q) ->
  triple t (\exists x, J x) Q.

(* ================================================================= *)
(** ** 派生结构规则 *)

(** 面对一个待证明的三元组，框架规则通常很难直接适用，因为它要求前置条件恰好形如
    [H \* H'] 且后置条件恰好形如 [Q \*+ H']（对某个 [H'] 而言）。例如，框架规则无法
    直接应用于形如 [triple t (H' \* H) (Q \*+ H')] 的证明义务，因为 [H' \* H] 并不
    匹配 [H \* H']。

    我们可以将框架规则与后果规则合二为一，得到「后果-框架规则」，从而克服这一局限。
    如下所示，该规则允许从一个三元组导出另一个三元组，而无需对涉及的两个三元组的
    前置条件和后置条件施加语法形态上的限制。 *)

Lemma triple_conseq_frame : forall H2 H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  triple t H Q.

(** **** 练习： 1 star，标准，特别有用 (triple_conseq_frame)

    证明合并后的后果-框架规则。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 提取规则 [triple_hpure] 假定前置条件形如 [\[P] \* H]。下方陈述的变体规则
    [triple_hpure'] 则假定前置条件仅包含纯部分，即形如 [\[P]]。 *)

(** **** 练习： 1 star，标准，可选 (triple_hpure')

    证明 [triple_hpure'] 确实是 [triple_hpure] 的推论。 *)

Lemma triple_hpure' : forall t (P:Prop) Q,
  (P -> triple t \[] Q) ->
  triple t \[P] Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End StructuralRules.

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 后果规则的证明 *)

(** 后果规则的证明依赖于确立全大步判断在减弱后置条件下的保持性。回顾在 [eval s t Q1]
    中，后置条件 [Q1] 是从 [(s,t)] 可达配置集合的一个过近似。因此，若 [Q1] 包含于更大
    的集合 [Q2] 中，则 [Q2] 同样是从 [(s,t)] 可达配置集合的过近似。形式化证明是一次
    直接的归纳。 *)

Lemma eval_conseq : forall s t Q1 Q2,
  eval s t Q1 ->
  Q1 ===> Q2 ->
  eval s t Q2.
Proof using.
  introv M W.
  asserts W': (forall v h, Q1 v h -> Q2 v h). { auto. } clear W.
  induction M; try solve [ constructors* ].
Qed.

(** 由此可直接导出后果规则。 *)

Lemma triple_conseq : forall t H' Q' H Q,
  triple t H' Q' ->
  H ==> H' ->
  Q' ===> Q ->
  triple t H Q.
Proof using. unfolds triple. introv M MH MQ HF. applys* eval_conseq. Qed.

(* ================================================================= *)
(** ** 框架规则的证明 *)

(** 我们希望确立的第二条关键性质是「框架规则」。框架规则断言：若规约 [triple H t Q]
    成立，则对任意 [H'] 均可导出 [triple (H \* H') t (Q \*+ H')]。回顾第 [Hprop]
    章，算子 [Q \*+ H'] 是 [fun x => (Q x \* H')] 的记法。

    直观上，若项 [t] 在堆 [H] 中安全执行，则在将 [H] 与不相交部分 [H'] 扩充后的任意堆中，
    该项也应具有类似行为；而且 [t] 的求值在整个执行过程中都不应修改这部分状态 [H']。 *)

(** 框架规则证明的核心在于论证：[eval] 在与不相交堆片扩充下保持稳定。 *)

Lemma eval_frame : forall h1 h2 t Q,
  eval h1 t Q ->
  Fmap.disjoint h1 h2 ->
  eval (h1 \u h2) t (Q \*+ (= h2)).

(** 该证明通过归纳完成。最有趣的一步是内存分配。在使用 [eval_ref] 构造的导出式中，
    我们已知某性质对所有相对于 [h1] 新鲜的位置 [p] 成立，而需要证明该性质对所有相对于
    [h1 \u h2] 新鲜的位置 [p] 成立。这相当于缩小了可用于分配的位置 [p] 的集合，因此
    结论自然成立。 *)

Proof using.
  introv M HD. gen h2. induction M; intros;
    try solve [ hint hstar_intro; constructors* ].
    { rename M into M1, H into M2, IHM into IH1, H0 into IH2.
    specializes IH1 HD. applys eval_seq IH1. introv HK.
    lets (h1'&h2'&K1'&K2'&KD&KU): hstar_inv HK. subst. applys* IH2. }
  { rename M into M1, H into M2, IHM into IH1, H0 into IH2.
    specializes IH1 HD. applys eval_let IH1. introv HK.
    lets (h1'&h2'&K1'&K2'&KD&KU): hstar_inv HK. subst. applys* IH2. }
  { (* 这里是关于内存分配的有趣情况。 *)
    rename H into M. applys eval_ref. intros p Hp.
    rewrite Fmap.indom_union_eq in Hp. rew_logic in Hp.
    destruct Hp as [Hp1 Hp2].
    rewrite* Fmap.update_union_not_r. applys hstar_intro.
    { applys* M. } { auto. } { applys* Fmap.disjoint_update_not_r. } }
  { applys eval_get. { rewrite* Fmap.indom_union_eq. }
    { rewrite* Fmap.read_union_l. applys* hstar_intro. } }
  { applys eval_set. { rewrite* Fmap.indom_union_eq. }
    { rewrite* Fmap.update_union_l. applys hstar_intro.
      { auto. } { auto. } { applys* Fmap.disjoint_update_l. } } }
  { applys eval_free. { rewrite* Fmap.indom_union_eq. }
    { rewrite* Fmap.remove_disjoint_union_l. applys hstar_intro.
      { auto. } { auto. } { applys* Fmap.disjoint_remove_l. } } }
Qed.

(** 框架规则由 [eval_frame] 与 [eval_conseq] 导出。 *)

Lemma triple_frame : forall t H Q H',
  triple t H Q ->
  triple t (H \* H') (Q \*+ H').
Proof.
  introv M. intros h HF. lets (h1&h2&M1&M2&MD&MU): hstar_inv (rm HF).
  subst. specializes M M1. applys eval_conseq.
  { applys eval_frame M MD. } { xsimpl. intros h' ->. applys M2. }
Qed.

(* ================================================================= *)
(** ** 提取规则的证明 *)

(** 提取规则通过展开 [triple] 的定义，并对「输入状态满足前置条件」这一假设进行反演来证明。 *)

Lemma triple_hpure : forall t (P:Prop) H Q,
  (P -> triple t H Q) ->
  triple t (\[P] \* H) Q.
Proof using.
  introv M. intros h (h1&h2&M1&M2&D&U). destruct M1 as (M1&HP).
  lets E: hempty_inv HP. subst. rewrite Fmap.union_empty_l. applys~ M.
Qed.

(** **** 练习： 1 star，标准，特别有用 (triple_hexists)

    证明 [triple_hexists]。 *)

Lemma triple_hexists : forall t (A:Type) (J:A->hprop) Q,
  (forall (x:A), triple t (J x) Q) ->
  triple t (hexists J) Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 命名堆的规则 *)

(** 要证明 [triple t H Q]，只需表明：对于满足 [H] 的任意堆 [h]，三元组 [triple t (= h) Q]
    成立。换言之，尽管谓词 [triple] 抽象掉了输入堆，在技术上我们仍然可以引入一个实体 [h]，
    用来指代 [t] 求值时当前所处的具体堆。（一个用例将出现在后面的章节 [WPsem] 的引理
    [wp_equiv_2] 中。） *)

(** **** 练习： 1 star，标准，可选 (triple_named_heap)

    证明推理规则 [hoare_named_heap]。 *)

Lemma triple_named_heap : forall t H Q,
  (forall h, H h -> triple t (= h) Q) ->
  triple t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 可选内容 *)

(* ================================================================= *)
(** ** 存在量词的另一种结构规则 *)

Module AlternativeExistentialRule.

(** 传统的分离逻辑论文并不包含 [triple_hexists]，而是包含一条此处称为 [triple_hexists2]
    的规则，它在前置条件与后置条件中同时带有存在量词。如下所示，在有后果规则的前提下，
    这两条规则是等价的。 *)

(** **** 练习： 2 stars，标准，特别有用 (triple_hexists2)

    使用 [triple_hexists]、[triple_conseq] 以及策略 [xsimpl]，证明 [triple_hexists2]
    是可导出的。 *)

Lemma triple_hexists2 : forall A (Hof:A->hprop) (Qof:A->val->hprop) t,
  (forall x, triple t (Hof x) (Qof x)) ->
  triple t (\exists x, Hof x) (fun v => \exists x, Qof x v).
Proof using. (* 在这里填写 *) Admitted.

(* [] *)

(** **** 练习： 2 stars，标准，特别有用 (triple_hexists_of_triple_hexists2)

    反过来，使用 [triple_hexists2]、[triple_conseq] 以及策略 [xsimpl]，证明
    [triple_hexists] 是可导出的。（当然，在此证明中不得使用 [triple_hexists]。） *)

Lemma triple_hexists_of_triple_hexists2 : forall t (A:Type) (Hof:A->hprop) Q,
  (forall x, triple t (Hof x) Q) ->
  triple t (\exists x, Hof x) Q.
Proof using. (* 在这里填写 *) Admitted.

(* [] *)

(** 与 [triple_hexists2] 相比，[triple_hexists] 的表述更加简洁，在实践中也更容易使用。 *)

End AlternativeExistentialRule.

(* ================================================================= *)
(** ** 小步语义 *)

(** 假设一门语言的形式化语义并非大步风格，而是小步风格。此时有哪些方案可用于形式化
    完全正确性三元组？我们将讨论两种方法。第一种方法是将小步判断与全大步判断形式化地
    关联起来；第二种方法则是直接基于小步判断定义三元组。在阐述这两种方法之前，我们先
    给出小步语义的形式化定义。 *)

(** 判断 [step s t s' t'] 描述小步归约关系：它断言程序配置 [(s,t)] 可以走一步归约到达
    程序配置 [(s',t')]。其定义是标准的。 *)

Inductive step : heap -> trm -> heap -> trm -> Prop :=

(* 语境规则 *)
| step_seq_ctx : forall s1 s2 t1 t1' t2,
    step s1 t1 s2 t1' ->
    step s1 (trm_seq t1 t2) s2 (trm_seq t1' t2)
| step_let_ctx : forall s1 s2 x t1 t1' t2,
    step s1 t1 s2 t1' ->
    step s1 (trm_let x t1 t2) s2 (trm_let x t1' t2)

(* 归约规则 *)
| step_fun : forall s x t1,
    step s (trm_fun x t1) s (val_fun x t1)
| step_fix : forall s f x t1,
    step s (trm_fix f x t1) s (val_fix f x t1)
| step_app_fun : forall s v1 v2 x t1,
    v1 = val_fun x t1 ->
    step s (trm_app v1 v2) s (subst x v2 t1)
| step_app_fix : forall s v1 v2 f x t1,
    v1 = val_fix f x t1 ->
    step s (trm_app v1 v2) s (subst x v2 (subst f v1 t1))
| step_if : forall s b t1 t2,
    step s (trm_if (val_bool b) t1 t2) s (if b then t1 else t2)
| step_seq : forall s t2 v1,
    step s (trm_seq v1 t2) s t2
| step_let : forall s x t2 v1,
    step s (trm_let x v1 t2) s (subst x v1 t2)

(* 原始操作 *)
| step_add : forall s n1 n2,
    step s (val_add (val_int n1) (val_int n2)) s (val_int (n1 + n2))
| step_div : forall s n1 n2,
    n2 <> 0 ->
    step s (val_div (val_int n1) (val_int n2)) s (Z.quot n1 n2)
| step_rand : forall s n n1,
    0 <= n1 < n ->
    step s (val_rand (val_int n)) s (val_int n1)
| step_ref : forall s v p,
    ~ Fmap.indom s p ->
    step s (val_ref v) (Fmap.update s p v) (val_loc p)
| step_get : forall s p,
    Fmap.indom s p ->
    step s (val_get (val_loc p)) s (Fmap.read s p)
| step_set : forall s p v,
    Fmap.indom s p ->
    step s (val_set (val_loc p) v) (Fmap.update s p v) val_unit
| step_free : forall s p,
    Fmap.indom s p ->
    step s (val_free (val_loc p)) (Fmap.remove s p) val_unit.

(** 判断 [steps s t s' t'] 对应于 [step] 的自反传递闭包。具体而言，它断言配置
    [(s,t)] 可以通过零步、一步或多步归约到达 [(s',t')]。 *)

Inductive steps : heap -> trm -> heap -> trm -> Prop :=
  | steps_refl : forall s t,
      steps s t s t
  | steps_step : forall s1 s2 s3 t1 t2 t3,
      step s1 t1 s2 t2 ->
      steps s2 t2 s3 t3 ->
      steps s1 t1 s3 t3.

Lemma steps_of_step : forall s1 s2 t1 t2,
  step s1 t1 s2 t2 ->
  steps s1 t1 s2 t2.
Proof using. introv M. applys steps_step M. applys steps_refl. Qed.

Lemma steps_trans : forall s1 s2 s3 t1 t2 t3,
  steps s1 t1 s2 t2 ->
  steps s2 t2 s3 t3 ->
  steps s1 t1 s3 t3.
Proof using.
  introv M1. induction M1; introv M2. { auto. } { constructors*. }
Qed.

(** 谓词 [trm_is_val t] 断言 [t] 是一个值。 *)

Definition trm_is_val (t:trm) : Prop :=
  match t with trm_val v => True | _ => False end.

(** 考虑配置 [(s,t)]，其中 [t] 不是值。若该配置无法执行任何归约步骤，则称其【卡住|Stuck】。
    反之，能够走一步归约的配置 [(s,t)] 称为【可归约|Reducible】。 *)

Definition reducible (s:heap) (t:trm) : Prop :=
  exists s' t', step s t s' t'.

(** 值不是可归约的。 *)

Lemma reducible_val_inv : forall s v,
  ~ reducible s v.
Proof using. introv (s'&t'&M). inverts M. Qed.

(** 谓词 [notstuck s t] 断言 [t] 要么是值，要么是可归约的。 *)

Definition notstuck (s:heap) (t:trm) : Prop :=
  trm_is_val t \/ reducible s t.

(* ================================================================= *)
(** ** 小步语义与全大步语义的等价性 *)

(** 若我们将全大步语义视作开发的起点，那么 [triple] 的定义相对于该语义显然是可靠的，
    因为它直接得出结论 [eval s t Q]。然而，若我们将小步语义视作起点，则要确立可靠性，
    就必须证明 [triple t H Q] 能够确保 [t] 在满足 [H] 的堆中的所有可能求值：（1）都会
    终止，（2）必然到达一个值；此外，（3）所得的值与最终状态必须满足后置条件 [Q]。
    下面我们先形式化这三条性质。 *)

(** 判断 [terminates s t] 以归纳方式定义。若从 [(s,t)] 出发走出的任意一步都到达一个
    会终止的配置，则称从 [(s,t)] 出发的执行终止。注意，已经到达值的配置无法再走任何
    一步，因此被视作终止的。 *)

Inductive terminates : heap->trm->Prop :=
  | terminates_step : forall s t,
      (forall s' t', step s t s' t' -> terminates s' t') ->
      terminates s t.

(** 判断 [safe s t] 断言没有任何执行会到达卡住的项。换言之，对于从 [(s,t)] 可达的任意
    配置 [(s',t')]，[(s',t')] 要么是值，要么是可归约的。 *)

Definition safe (s:heap) (t:trm) : Prop :=
  forall s' t', steps s t s' t' -> notstuck s' t'.

(** 判断 [correct s t Q] 断言：若 [(s,t)] 的执行到达某个最终配置，则该最终配置满足
    [Q]。 *)

Definition correct (s:heap) (t:trm) (Q:val->hprop) : Prop :=
  forall s' v, steps s t s' v -> Q v s'.

(** [safe] 与 [correct] 的合取对应「部分正确性」；[safe]、[correct] 与 [terminates]
    的合取对应「完全正确性」。我们希望证明的可靠性定理确立 [triple t H Q] 蕴含完全
    正确性：

    triple t H Q ->
    forall s, H s -> terminates s t /\ safe s t /\ correct s t Q.

    为了证明可靠性，我们引入一个名为 [seval] 的归纳谓词，以小步风格刻画完全正确性。
    一方面，我们证明 [seval] 蕴含 [safe]、[correct] 与 [terminates]；另一方面，我们
    证明 [seval] 与全大步判断 [eval] 相关联。

    判断 [seval s t Q] 断言 [(s,t)] 的任意执行都会终止并到达满足 [Q] 的配置。在
    「基本」情形下，若终止配置 [(s,v)] 满足 [Q]，则 [seval s v Q] 成立。在「步进」
    情形下，若（1）配置 [(s,t)] 是可归约的，且（2）对于 [(s,t)] 可能走出的任意一步
    [(s',t')]，谓词 [seval s' t' Q] 均成立，则 [seval s t Q] 成立。 *)

Inductive seval : heap->trm->(val->hprop)->Prop :=
  | seval_val : forall s v Q,
      Q v s ->
      seval s v Q
  | seval_step : forall s t Q,
      reducible s t -> (* (exists s' t', step s t s' t') *)
      (forall s' t', step s t s' t' -> seval s' t' Q) ->
      seval s t Q.

(** **** 练习： 2 stars，标准，可选 (seval_val_inv)

    作为熟悉 [seval] 的热身，请证明如下反演引理，它断言给定值 [v]，性质 [seval s v Q]
    蕴含 [Q s v]。 *)

Lemma seval_val_inv : forall s v Q,
  seval s v Q ->
  Q v s.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 我们先证明 [seval] 的三条关键性质：停机性、安全性与正确性。 *)

(** **** 练习： 2 stars，标准，特别有用 (seval_terminates)

    证明 [seval] 刻画了停机性。 *)

Lemma seval_terminates : forall s t Q,
  seval s t Q ->
  terminates s t.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，特别有用 (seval_safe)

    证明 [seval] 刻画了安全性。 *)

Lemma seval_safe : forall s t Q,
  seval s t Q ->
  safe s t.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，特别有用 (seval_correct)

    证明 [seval] 刻画了正确性。 *)

Lemma seval_correct : forall s t Q,
  seval s t Q ->
  correct s t Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 我们可以将上述三条结果汇总为 [seval] 的可靠性定理。 *)

Lemma seval_sound : forall s t Q,
  seval s t Q ->
  terminates s t /\ safe s t /\ correct s t Q.
Proof using.
  introv M. splits.
  { applys* seval_terminates. }
  { applys* seval_safe. }
  { applys* seval_correct. }
Qed.

(** 下面我们确立全大步求值判断蕴含基于小步的判断 [seval]。该证明通过对全大步关系进行
    归纳完成，并依赖若干辅助引理：这些引理表明，对于每一种项构造子，[seval] 判断都
    满足模仿全大步求值规则的相应规则。下面我们先给出这些辅助引理。 *)

Lemma seval_fun : forall s x t1 Q,
  Q (val_fun x t1) s ->
  seval s (trm_fun x t1) Q.
Proof using.
  introv M. applys seval_step.
  { do 2 esplit. constructor. }
  { introv R. inverts R. { applys seval_val. applys M. } }
Qed.

Lemma seval_fix : forall s f x t1 Q,
  Q (val_fix f x t1) s ->
  seval s (trm_fix f x t1) Q.
Proof using.
  introv M. applys seval_step.
  { do 2 esplit. constructor. }
  { introv R. inverts R. { applys seval_val. applys M. } }
Qed.

Lemma seval_app_fun : forall s x v1 v2 t1 Q,
  v1 = val_fun x t1 ->
  seval s (subst x v2 t1) Q ->
  seval s (trm_app v1 v2) Q.
Proof using.
  introv E M. applys seval_step.
  { do 2 esplit. applys* step_app_fun. }
  { introv R. invert R; try solve [intros; false].     introv -> -> -> -> -> R. inverts E. applys M. }
Qed.

Lemma seval_app_fix : forall s f x v1 v2 t1 Q,
  v1 = val_fix f x t1 ->
  seval s (subst x v2 (subst f v1 t1)) Q ->
  seval s (trm_app v1 v2) Q.
Proof using.
  introv E M. applys seval_step.
  { do 2 esplit. applys* step_app_fix. }
  { introv R. invert R; try solve [intros; false].     introv -> -> -> -> -> R. inverts E. applys M. }
Qed.

(** **** 练习： 5 stars，标准，特别有用 (seval_seq)

    为 [seval] 证明顺序表达式的大步推理规则。 *)

Lemma seval_seq : forall s t1 t2 Q1 Q,
  seval s t1 Q1 ->
  (forall s1 v1, Q1 v1 s1 -> seval s1 t2 Q) ->
  seval s (trm_seq t1 t2) Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 5 stars，标准，可选 (seval_let)

    [seval_let] 的证明与 [seval_seq] 相同。我们同样将其作为习题留给读者，以免泄露
    前一道题的解答。 *)

Lemma seval_let : forall s x t1 t2 Q1 Q,
  seval s t1 Q1 ->
  (forall s1 v1, Q1 v1 s1 -> seval s1 (subst x v1 t2) Q) ->
  seval s (trm_let x t1 t2) Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Lemma seval_if : forall s b t1 t2 Q,
  seval s (if b then t1 else t2) Q ->
  seval s (trm_if b t1 t2) Q.
Proof using.
  introv M. applys seval_step.
  { do 2 esplit. constructors*. }
  { introv R. inverts R; tryfalse. { applys M. } }
Qed.

(** 现在我们可以通过归纳证明全大步判断蕴含基于小步的判断 [seval]。注意，反方向的蕴含
    同样成立，不过确立可靠性并不需要它。 *)

Lemma seval_of_eval : forall s t Q,
  eval s t Q ->
  seval s t Q.
Proof using.
  introv M. induction M.
  { applys* seval_val. }
  { applys* seval_fun. }
  { applys* seval_fix. }
  { applys* seval_app_fun. }
  { applys* seval_app_fix. }
  { applys* seval_seq. }
  { applys* seval_let. }
  { applys* seval_if. }
  { applys seval_step.
    { do 2 esplit. applys* step_add. }
    { introv K. inverts K. applys* seval_val. } }
  { applys seval_step.
    { do 2 esplit. applys* step_div. }
    { introv K. inverts K. applys* seval_val. } }
  { applys seval_step.
    { do 2 esplit. applys* step_rand 0. math. }
    { introv K. inverts K; tryfalse. applys* seval_val. } }
  { applys seval_step.
    { forwards~ (p&D&N): (exists_fresh null s).
      do 2 esplit. applys* step_ref. }
    { introv K. inverts K; tryfalse. applys* seval_val. } }
  { applys seval_step.
    { do 2 esplit. applys* step_get. }
    { introv K. inverts K; tryfalse. applys* seval_val. } }
  { applys seval_step.
    { do 2 esplit. applys* step_set. }
    { introv K. inverts K; tryfalse. applys* seval_val. } }
  { applys seval_step.
    { do 2 esplit. applys* step_free. }
    { introv K. inverts K; tryfalse. applys* seval_val. } }
Qed.

(** 综合以上结果，我们得出分离逻辑相对于由关系 [step] 定义的小步语义的可靠性。 *)

Lemma soundness_small_step : forall t H Q,
  triple t H Q ->
  forall s, H s -> terminates s t /\ safe s t /\ correct s t Q.
Proof using.
  unfold triple. introv M Hs. specializes M Hs.
  lets R: seval_of_eval M. applys seval_sound R.
Qed.

(* ================================================================= *)
(** ** 基于小步语义的三元组 *)

(** 从小步语义出发构建分离逻辑的第二种可行方法是：直接基于 [seval] 定义 [triple]，
    而不引入全大步判断 [eval]。

    令 [striple] 表示基于 [seval] 构造的三元组。 *)

Definition striple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
  forall (s:heap), H s -> seval s t Q.

(** 第一步是检验这一新三元组定义的可靠性。该性质实际上已在上一节通过引理 [seval_sound]
    得以确立。 *)

Lemma striple_sound : forall t H Q,
  striple t H Q ->
  forall s, H s -> terminates s t /\ safe s t /\ correct s t Q.
Proof using. introv M Hs. specializes M Hs. applys seval_sound M. Qed.

(** 第二步是为 [striple] 确立推理规则。我们先从后果规则和框架规则开始。为此，我们需要
    直接为 [seval] 确立后果性质和框架性质。这些证明与 [eval] 上的对应证明有所不同。 *)

(** [seval] 的后果规则通过归纳确立。 *)

Lemma seval_conseq : forall s t Q Q',
  seval s t Q' ->
  Q' ===> Q ->
  seval s t Q.
Proof using.
  introv M WQ. induction M.
  { applys seval_val. applys* WQ. }
  { rename H1 into IH.
    applys seval_step.
    { auto. }
    { introv HR. applys* IH. } }
Qed.

(** 后果规则随之直接得出。 *)

Lemma striple_conseq : forall t H' Q' H Q,
  striple t H' Q' ->
  H ==> H' ->
  Q' ===> Q ->
  striple t H Q.
Proof using.
  introv M MH MQ HF. applys seval_conseq M MQ. applys* MH.
Qed.

(** [seval] 的框架性质同样通过归纳确立，不过证明过程更为复杂。 *)

Section stepsFrame.
Hint Constructors step.

Lemma seval_frame : forall h1 h2 t Q,
  seval h1 t Q ->
  Fmap.disjoint h1 h2 ->
  seval (h1 \u h2) t (Q \*+ (= h2)).
Proof using.
  introv M HD. gen h2. induction M; intros.
  { applys seval_val. applys* hstar_intro. }
  { rename H into M1, H0 into M2, H1 into IH2.
    applys seval_step.
    { unfolds reducible. clear M2 IH2. destruct M1 as (s'&t'&R).
      induction R; tryfalse; try solve [ do 2 esplit; constructors* ].
      { forwards* (s'&t'&R'): IHR. }
      { forwards* (s'&t'&R'): IHR. }
      { lets (p'&F&_): exists_fresh null (Fmap.union s h2). do 2 esplit.
        applys step_ref v p'. eauto. }
      { do 2 esplit. applys step_get. applys* Fmap.indom_union_l. }
      { do 2 esplit. applys step_set. applys* Fmap.indom_union_l. }
      { do 2 esplit. applys step_free. applys* Fmap.indom_union_l. } }
    { introv R. cuts (s1'&E'&D'&R'):
        (exists s1', s' = s1' \u h2 /\ Fmap.disjoint s1' h2 /\ step s t s1' t').
      { subst. applys* IH2. }
      clear M2 IH2.
      gen_eq su: (s \u h2). gen s.
      unfolds reducible. induction R; intros; subst; eauto.
      { destruct M1 as (s0&t0&R0).
        rename R into R1. forwards* (s1'&E&D&R1'): IHR s.
        { inverts R0. { eauto. } { inverts R1. } } }
      { destruct M1 as (s0&t0&R0).
        rename R into R1. forwards* (s1'&E&D&R1'): IHR s.
        { inverts R0. { eauto. } { inverts R1. } } }
      { rename H into D. rewrite Fmap.indom_union_eq in D. rew_logic in D.
        destruct D as (D1&D2). esplit. splits.
        { rewrite* Fmap.update_union_not_r. }
        { applys* Fmap.disjoint_update_not_r. }
        { eauto. } }
      { destruct M1 as (se&te&Re). inverts Re; tryfalse.
        rewrite* Fmap.read_union_l. }
      { destruct M1 as (se&te&Re). inverts Re; tryfalse. esplit. splits.
        { rewrite* Fmap.update_union_l. }
        { applys* Fmap.disjoint_update_l. }
        { eauto. } }
      { destruct M1 as (se&te&Re). inverts Re; tryfalse. esplit. splits.
        { rewrite* remove_disjoint_union_l. }
        { applys* Fmap.disjoint_remove_l. }
        { eauto. } } } }
Qed.

End stepsFrame.

(** [striple] 的框架规则随之由 [seval] 的框架性质与后果性质导出。 *)

Lemma striple_frame : forall t H Q H',
  striple t H Q ->
  striple t (H \* H') (Q \*+ H').
Proof.
  introv M. intros h HF. lets (h1&h2&M1&M2&MD&MU): hstar_inv (rm HF).
  subst. specializes M M1. applys seval_conseq.
  { applys seval_frame M MD. } { xsimpl. intros h' ->. applys M2. }
Qed.

(** 为了为 [striple] 确立其他推理规则，需要为 [seval] 证明大步风格的求值规则，例如
    前文陈述的引理 [seval_let]。 *)

(** 总之，直接基于小步风格的判断 [seval] 构建分离逻辑而不经过全大步判断 [eval] 的定义
    是完全可行的。不过，绝大部分证明工作量仍然存在，因为依然需要确立框架性质并导出诸如
    [seval_let] 之类的大步风格求值规则。 *)

(* ================================================================= *)
(** ** 准确定性语义下的分离逻辑三元组 *)

Module BakedInFrame.

(** 考虑这样一门编程语言：除了内存分配操作可以任选新鲜位置之外，其余部分都是确定的。
    对于这类语言，可以借助标准大步语义来定义分离逻辑三元组，所用的技术称为
    「【内嵌框架规则|Baked-In Frame Rule】」。令 [beval] 表示标准大步判断：
    [beval s t s' v] 断言项 [t] 在状态 [s] 中求值并在状态 [s'] 中产生值 [v]。
*)

Parameter beval : heap -> trm -> heap -> val -> Prop.

(** 首先，我们定义（完全正确性的）【霍尔三元组|Hoare Triple】，写作 [hoare t H Q]。
    该判断断言：从满足前置条件 [H] 的状态 [s] 出发，项 [t] 求值得到值 [v] 与状态 [s']，
    且二者共同满足后置条件 [Q]。形式化定义如下： *)

Definition hoare (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
  forall (s:heap), H s ->
  exists (s':heap) (v:val), beval s t s' v /\ Q v s'.

(** **** 练习： 2 stars，标准，特别有用 (hoare_conseq)

    为熟悉 [hoare] 判断，请证明霍尔三元组的后果规则。 *)

Lemma hoare_conseq : forall t H Q H' Q',
  hoare t H' Q' ->
  H ==> H' ->
  Q' ===> Q ->
  hoare t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 判断 [hoare t H Q] 满足后果规则，却不满足框架性质。你能构造出一个反例吗？ *)

(** 尽管如此，我们仍可以通过「内嵌」框架规则在 [hoare] 之上定义 [triple]。具体定义如下。 *)

Definition btriple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
  forall (H':hprop), hoare t (H \* H') (Q \*+ H').

(** 如下所示，这一定义天然满足框架规则。证明过程本质上利用了星号算子的结合律。 *)

(** **** 练习： 3 stars，标准，特别有用 (btriple_frame)

    证明 [btriple t H Q] 是一个满足框架规则的判断。 *)

Lemma btriple_frame : forall t H Q H',
  btriple t H Q ->
  btriple t (H \* H') (Q \*+ H').
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 前面我们借助【分离合取|Separating Conjunction】算子在 [hoare] 之上定义了
    [btriple]，形式为 [forall (H':hprop), hoare (H \* H') t (Q \*+ H')]。下面我们给出
    一个直接以堆和堆的并集表述的等价刻画。

    这一 [triple t H Q] 的替代定义断言：若 [h1] 满足前置条件 [H]，[h2] 描述状态的其余
    部分，则 [t] 的求值会在一个最终状态中产生值 [v]，且该最终状态可分解为某部分 [h1']
    与保持不变的 [h2]，使得 [v] 与 [h1'] 共同满足后置条件 [Q]。形式化定义如下： *)

Definition btriple_lowlevel (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
  forall h1 h2,
  Fmap.disjoint h1 h2 ->
  H h1 ->
  exists h1' v,
       Fmap.disjoint h1' h2
    /\ beval (h1 \u h2) t (h1' \u h2) v
    /\ Q v h1'.

(** 下面确立这一 [triple] 替代定义与原定义之间的等价性。 *)

Lemma btriple_iff_btriple_lowlevel : forall t H Q,
  btriple t H Q <-> btriple_lowlevel t H Q.
Proof using.
  unfold triple, btriple_lowlevel, hoare. iff M.
  { introv D P1.
    forwards (h'&v&HR&HQ): M (=h2) (h1 \u h2). { applys* hstar_intro. }
    destruct HQ as (h1'&h2'&N0&N1&N2&N3). subst.
    exists h1' v. auto. }
  { intros H' h. introv (h1&h2&N1&N2&D&U).
    forwards (h1'&v&D'&HR&HQ): M h1 h2; auto. subst.
    exists (h1' \u h2) v. split. { eauto. } { applys* hstar_intro. } }
Qed.

(** 借助内嵌框架规则的低层三元组定义，在形式化分离逻辑的某些扩展时可能颇为便利。 *)

(** 最后，我们探讨如何针对标准大步语义，为使用内嵌框架规则定义的三元组导出推理规则。
    考虑 let 绑定的大步求值规则 [beval_let]。 *)

Parameter beval_let : forall s1 s2 s3 v1 v2 x t1 t2,
  beval s1 t1 s2 v1 ->
  beval s2 (subst x v1 t2) s3 v2 ->
  beval s1 (trm_let x t1 t2) s3 v2.

(** **** 练习： 3 stars，标准，特别有用 (hoare_let)

    证明霍尔三元组关于 let 绑定的推理规则。 *)

Lemma hoare_let : forall x t1 t2 H Q Q1,
  hoare t1 H Q1 ->
  (forall v, hoare (subst x v t2) (Q1 v) Q) ->
  hoare (trm_let x t1 t2) H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，特别有用 (btriple_let)

    证明使用内嵌框架规则定义的分离逻辑三元组关于 let 绑定的推理规则。 *)

Lemma btriple_let : forall x t1 t2 Q1 H Q,
  btriple t1 H Q1 ->
  (forall v1, btriple (subst x v1 t2) (Q1 v1) Q) ->
  btriple (trm_let x t1 t2) H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End BakedInFrame.

(* ================================================================= *)
(** ** 历史注记 *)

(** 基于全大步语义的分离逻辑三元组定义是 [Charguéraud et al 2023] (in Bib.v) 的贡献。全大步
    语义由 [Schäfer et al 2016] (in Bib.v) 提出，最初应用于霍尔逻辑。本章末尾介绍的「内嵌
    框架规则」技术由 [Birkedal, Torp-Smith and Yang 2006] (in Bib.v) 提出，他们为高阶编程
    语言开发了首个分离逻辑。此后，该技术已在众多分离逻辑的形式化工作中得到了成功应用。 *)

(* 2026-12-06 15:08 *)
