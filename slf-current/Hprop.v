(** * Hprop: 堆谓词 *)

Set Implicit Arguments.
From SLF Require Export LibSepReference.
Import ProgramSyntax.

(* ################################################################# *)
(** * 初步介绍 *)

(** 前两章展示了如何使用【分离逻辑|Separation Logic】为程序编写【规约|Specification】
    并进行验证。接下来几章旨在说明如何为规约语句中的记号（如星号运算符）赋予形式化
    含义，如何形式化定义【分离三元组|Separation Triple】的概念，以及如何证明分离逻辑
    的推理规则。前两章使用的「x-策略」正是建立在这些规则之上的。 *)

(** 本章给出分离逻辑中核心【堆谓词|Heap Predicate】运算符的形式化定义：

    - [\[]] 表示空堆谓词，
    - [\[P]] 表示【纯事实|Pure Fact】，
    - [p ~~> v] 表示刻画【单元素堆|Singleton Heap】的谓词，
    - [H1 \* H2] 表示【分离合取|Separating Conjunction】，
    - [Q1 \*+ H2] 表示【后置条件|Postcondition】与堆谓词之间的分离合取，
    - [\exists x, H] 表示【存在量词|Existential Quantifier】。 *)

(** 首先，我们定义【堆|Heap】类型 [heap]，用于表示内存状态或内存状态的一部分。

    在分离逻辑中，规约通过「堆谓词」表达，即定义在堆上的谓词，其类型为 [heap->Prop]。
    我们将 [hprop] 定义为该类型的简写。

    按本课程的惯例：

    - [H] 表示类型为 [hprop] 的堆谓词，用于描述一部分状态；
    - [Q] 表示类型为 [val->hprop] 的后置条件，用于同时描述结果值与一部分状态。 *)

(* ================================================================= *)
(** ** 内存状态的描述 *)

(** 为了对【指令式|Imperative】程序进行推理，分离逻辑依靠堆谓词来描述内存状态。
    顾名思义，「堆谓词」是定义在堆（即内存状态）上的谓词。诸如 [p ~~> n] 或
    [H1 \* H2] 的堆谓词具有类型 [heap -> Prop]，其中类型 [heap] 对应一个用于描述
    部分内存内容的【有限映射|Finite Map】。下面我们给出 [heap] 及堆谓词类型的形式化
    定义。 *)

(** 在前几章中，我们假定了表示程序值的类型 [val] 和表示内存【位置|Location】的类型
    [loc]。具体定义将在后续的 [Rules] 一章给出。此处我们关注类型 [heap] 的定义，
    它用于描述程序执行过程中的内存内容。 *)

(** 一个 [heap] 是从位置到值的有限映射。文件 [LibSepFmap.v] 提供了自包含的有限映射
    形式化。类型为 [fmap A B] 的对象表示将类型为 [A] 的键绑定到类型为 [B] 的值的有限
    映射。我们将类型 [heap] 定义为从位置（类型为 [loc]）到程序值（类型为 [val]）的
    映射。在内部实现上，[fmap A B] 是类型为 [A -> option B] 的函数，与 LF 卷中的
    [Maps.v] 类似。 *)

Definition heap : Type := fmap loc val.

(** 文件 [LibSepReference] 引入了模块名 [Fmap] 作为 [LibSepFmap] 的简写。与有限映射
    相关的主要操作包括：

    - [Fmap.empty] 表示空状态，
    - [Fmap.single p v] 表示单元素状态，即位置 [p] 处唯一一个内容为 [v] 的单元，
    - [Fmap.union h1 h2] 表示两个状态 [h1] 与 [h2] 的并集，
    - [Fmap.disjoint h1 h2] 断言 [h1] 与 [h2] 的定义域不相交。

    注意，仅当两个参数的定义域不相交时，并集运算才满足交换律。本课程中我们只考虑
    【不交并|Disjoint Union】，因此交换律始终成立。

    此后，为提高证明中语句的可读性，我们为堆的并集引入【记法|Notation】 [h1 \u h2]。 *)

Notation "h1 \u h2" := (Fmap.union h1 h2) (at level 37, right associativity).

(* ================================================================= *)
(** ** 堆谓词 *)

(** 在分离逻辑中，状态使用类型为 [hprop] 的「堆谓词」来描述。 *)

Definition hprop := heap -> Prop.

(** [H] 表示堆谓词。 *)

Implicit Type H : hprop.

(** 分离逻辑的一个重要特点在于，实践中定义和使用的所有堆谓词都是由少数几个基本
    【组合子|Combinator】构造而成的。换言之，除了定义这些组合子本身外，我们永远不会
    直接将自定义堆谓词定义为状态上的函数。 *)

(** 接下来我们介绍最重要的几个组合子，它们在前两章中已被广泛使用。 *)

(** 谓词 [hempty] 通常写作 [\[]]，用于刻画空堆。 *)

Definition hempty : hprop :=
  fun (h:heap) => (h = Fmap.empty).

Notation "\[]" := (hempty) (at level 0).

(** 纯事实谓词写作 [\[P]]，它刻画空状态，并同时断言命题 [P] 为真。 *)

Definition hpure (P:Prop) : hprop :=
  fun (h:heap) => (h = Fmap.empty) /\ P.

Notation "\[ P ]" := (hpure P) (at level 0, format "\[ P ]").

(** 单元素堆谓词写作 [p ~~> v]，它刻画仅含单个已分配单元的状态，该单元位于位置 [p]，
    存储值为 [v]。 *)

Definition hsingle (p:loc) (v:val) : hprop :=
  fun (h:heap) => (h = Fmap.single p v).

Notation "p '~~>' v" := (hsingle p v) (at level 32).

(** 「分离合取」写作 [H1 \* H2]，它刻画可以分解为两个不相交部分的状态，其中一部分满足
    [H1]，另一部分满足 [H2]。 *)

Definition hstar (H1 H2 : hprop) : hprop :=
  fun (h:heap) => exists h1 h2, H1 h1
                             /\ H2 h2
                             /\ Fmap.disjoint h1 h2
                             /\ h = h1 \u h2.

Notation "H1 '\*' H2" := (hstar H1 H2) (at level 41, right associativity).

(** 堆谓词的存在量词写作 [\exists x, H]，它刻画对某个 [x] 满足 [H] 的堆。变量 [x]
    具有任意类型 [A]。 *)

(** 记法 [\exists x, H] 代表 [hexists (fun x => H)]。同样也支持广义记法
    [\exists x1 ... xn, H]。

    [hexists] 的定义略具技术性，现阶段不必完全掌握。本章末尾会提供更多说明。 *)

Definition hexists (A:Type) (J:A->hprop) : hprop :=
  fun (h:heap) => exists x, J x h.

Notation "'\exists' x1 .. xn , H" :=
  (hexists (fun x1 => .. (hexists (fun xn => H)) ..))
  (at level 39, x1 binder, H at level 50, right associativity,
   format "'[' '\exists' '/ '  x1  ..  xn , '/ '  H ']'").

(** 在 [hprop] 中也可以进行【全称量化|Universal Quantification】，但它只用于分离逻辑中
    更高级的特性。我们将其推迟到 [Wand] 一章中介绍。 *)

(** 上述所有定义在建立相应的引入与消去引理后，最终都会设为 [Opaque]，从而不再允许执行
    诸如 [unfold hstar] 的操作。不透明性对于确保证明不依赖于定义细节至关重要。 *)

(* ================================================================= *)
(** ** 堆谓词的外延性 *)

(** 在分离逻辑中工作时，能够陈述堆谓词之间的相等关系极为便利。例如，我们希望以等式形式
    确立星号运算符的结合律： *)

Parameter hstar_assoc_statement : forall H1 H2 H3,
  ((H1 \* H2) \* H3) = (H1 \* (H2 \* H3)).

(** 当 [H1] 和 [H2] 具有类型 [hprop]（即 [heap->Prop]）时，如何证明形如 [H1 = H2]
    的目标？直观上，[H] 和 [H'] 相等当且仅当它们刻画完全相同的堆集合，即
    [forall (h:heap), H1 h <-> H2 h]。

    这种推理原则是一种特定形式的外延性性质，在 Rocq 中并非默认可用。但若我们用一条名为
    「【谓词外延性|Predicate Extensionality】」的标准公理扩展 Rocq 的逻辑，便可以安全地
    假定它。 *)

Axiom predicate_extensionality : forall (A:Type) (P Q:A->Prop),
  (forall x, P x <-> Q x) ->
  P = Q.

(** 将上述 [P] 和 [Q] 特化为类型 [hprop]，便恰好得到所需的外延性原理。 *)

Lemma hprop_eq : forall (H1 H2:hprop),
  (forall (h:heap), H1 h <-> H2 h) ->
  H1 = H2.
Proof using. apply predicate_extensionality. Qed.

(** 关于外延性公理的更多信息可见本章末尾。 *)

(* ================================================================= *)
(** ** 运算符的基本性质 *)

(** 利用外延性，可以确立分离逻辑运算符的以下性质（将在本章稍后证明）。 *)

(** (1) 星号运算符满足结合律。 *)

Parameter hstar_assoc : forall H1 H2 H3,
  (H1 \* H2) \* H3 = H1 \* (H2 \* H3).

(** (2) 星号运算符满足交换律。 *)

Parameter hstar_comm : forall H1 H2,
   H1 \* H2 = H2 \* H1.

(** (3) 空堆谓词是星号运算符的【单位元|Neutral Element】。

    由于星号满足交换律，断言 [hempty] 是 [hstar] 的左单位元与断言其为右单位元等价。
    我们任选其一，陈述左单位元性质。 *)

Parameter hstar_hempty_l : forall H,
  \[] \* H = H.

(** (4) 存在量词可以从星号中「提取」出来，即 [(\exists x, J x) \* H] 等价于
    [\exists x, (J x \* H)]。 *)

Parameter hstar_hexists : forall A (J:A->hprop) H,
  (\exists x, J x) \* H = \exists x, (J x \* H).

(** (5) 纯事实可以从星号中提取出来。 *)

Parameter hstar_hpure_l : forall P H h,
  (\[P] \* H) h = (P /\ H h).

(* ================================================================= *)
(** ** 后置条件：类型、语法与外延性 *)

(** 规约采用 [triple t H Q] 的形式，其中 [t] 是项，[H] 是类型为 [hprop] 的
    【前置条件|Precondition】，[Q] 是后置条件。

    例如，对位置 [p] 的读取操作（在 OCaml 中写作 [!p]）的规约为：
    [triple <{ !p }> (p ~~> v) (fun r => (p ~~> v) \* \[r = v])]。

    一般而言，后置条件的类型为 [val -> hprop]，等价于 [val -> heap -> Prop]。因此，
    后置条件同时刻画输出值与输出状态的性质。 *)

Implicit Type Q : val -> hprop.

(** 一种常见操作是用另一部分状态的描述来扩充后置条件。该操作写作 [Q \*+ H]，它只是
    [fun x => (Q x \* H)] 的便捷记法。我们将在下一章陈述【框架规则|Frame Rule】时
    特别用到这一运算符。 *)

Notation "Q \*+ H" := (fun x => hstar (Q x) H) (at level 40).

(** 直观上，要证明两个后置条件 [Q1] 和 [Q2] 相等，只需证明对任意值 [v]，堆谓词
    [Q1 v] 和 [Q2 v] 相等即可。

    同样，我们需要的外延性性质并未内置于 Rocq 中，而需要另一条名为
    「【函数外延性|Functional Extensionality】」的公理。 *)

Axiom functional_extensionality : forall A B (f g:A->B),
  (forall x, f x = g x) ->
  f = g.

(** 所需的后置条件相等性质可直接由该公理推出。 *)

Lemma qprop_eq : forall (Q1 Q2:val->hprop),
  (forall (v:val), Q1 v = Q2 v) ->
  Q1 = Q2.
Proof using. apply functional_extensionality. Qed.

(* ================================================================= *)
(** ** 基本运算符的引入与反演引理 *)

(** 本节给出一组刻画堆谓词定义性质的引理，包括用于证明形如 [H h] 目标的
    「【引入引理|Introduction Lemma】」，以及用于从形如 [H h] 假设中提取信息的
    「【反演引理|Inversion Lemma】」。在后续章节建立推理规则时，这些引理将被广泛
    使用。 *)

Implicit Types P : Prop.
Implicit Types v : val.

(** 引入引理展示了如何针对不同形式的堆谓词 [H] 证明形如 [H h] 的目标。 *)

Lemma hempty_intro :
  \[] Fmap.empty.
Proof using.
(** 【策略|Tactic】 [hnf] 意为「【头范式|Head Normal Form】」，用于展开头部常量。 *)
  hnf. auto.
Qed.

Lemma hpure_intro : forall P,
  P ->
  \[P] Fmap.empty.
Proof using. introv M. hnf. auto. Qed.

Lemma hsingle_intro : forall p v,
  (p ~~> v) (Fmap.single p v).
Proof using. intros. hnf. auto. Qed.

Lemma hstar_intro : forall H1 H2 h1 h2,
  H1 h1 ->
  H2 h2 ->
  Fmap.disjoint h1 h2 ->
  (H1 \* H2) (h1 \u h2).
Proof using. intros. exists* h1 h2. Qed.

Lemma hexists_intro : forall A (x:A) (J:A->hprop) h,
  J x h ->
  (\exists x, J x) h.
Proof using. introv M. hnf. eauto. Qed.

(** 反演引理展示了如何针对不同形式的堆谓词 [H]，从形如 [H h] 的假设中提取信息。 *)

Lemma hempty_inv : forall h,
  \[] h ->
  h = Fmap.empty.
Proof using. introv M. hnf in M. auto. Qed.

Lemma hpure_inv : forall P h,
  \[P] h ->
  P /\ h = Fmap.empty.
Proof using. introv M. hnf in M. autos*. Qed.

Lemma hsingle_inv: forall p v h,
  (p ~~> v) h ->
  h = Fmap.single p v.
Proof using. introv M. hnf in M. auto. Qed.

Lemma hstar_inv : forall H1 H2 h,
  (H1 \* H2) h ->
  exists h1 h2, H1 h1 /\ H2 h2 /\ Fmap.disjoint h1 h2 /\ h = h1 \u h2.
Proof using. introv M. hnf in M. eauto. Qed.

Lemma hexists_inv : forall A (J:A->hprop) h,
  (\exists x, J x) h ->
  exists x, J x h.
Proof using. introv M. hnf in M. eauto. Qed.

(* ================================================================= *)
(** ** 基本性质的证明 *)

(** 本章前文陈述了分离逻辑运算符的基本性质，本节给出它们的证明。为避免命名冲突，
    我们将这些新语句封装在一个模块中。 *)

Module HpropProofs.

(* ----------------------------------------------------------------- *)
(** *** 存在量词的提取 *)

(** 下面证明 [(\exists x, J x) \* H] 等价于 [\exists x, (J x \* H)]。

    注意，Rocq 默认不显示任何括号，这可能略显困惑。你可以执行
    [Set Printing Parentheses] 来更清晰地跟进证明。 *)

Lemma hstar_hexists : forall A (J:A->hprop) H,
  (\exists x, J x) \* H = \exists x, (J x \* H).
Proof using.
(** 首先，我们通过 [hprop_eq] 或 [himpl_antisym] 利用外延性。 *)
  intros. apply hprop_eq. split.
(** 接着展开 [==>]、[hexists] 与 [hstar] 的定义。 *)
  { intros (h1&h2&M1&M2&D&U). destruct M1 as (x&M1). exists* x h1 h2. }
  { intros (x&M). destruct M as (h1&h2&M1&M2&D&U). exists h1 h2.
    splits~. exists* x. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** 分离合取的单位元 *)

(** **** 练习： 3 stars，标准，特别有用 (hstar_hempty_l)

    证明空堆谓词是星号运算符的单位元。你需要利用「与空映射取并集是恒等操作」这一
    事实，它由引理 [Fmap.union_empty_l] 刻画：

  Check Fmap.union_empty_l : forall h,
    Fmap.empty \u h = h.
*)

Lemma hstar_hempty_l : forall H,
  \[] \* H = H.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 分离合取的交换律 *)

(** 接下来我们证明星号运算符的交换律，即 [H1 \* H2] 等价于 [H2 \* H1]。由对称性可知，
    只需证明单方向的【蕴含式|Entailment】，例如 [H1 \* H2 ==> H2 \* H1]。对任意堆谓词
    二元运算符的对称性论证由下方引理 [hprop_op_comm] 刻画。 *)

Lemma hprop_op_comm : forall (op:hprop->hprop->hprop),
  (forall H1 H2 h, op H1 H2 h -> op H2 H1 h) ->
  (forall H1 H2, op H1 H2 = op H2 H1).
Proof using. introv M. intros. apply hprop_eq. split; apply M. Qed.

(** 为证明星号的交换律，我们需要利用「两个定义域不相交的有限映射的并集满足交换律」
    这一事实，它由有限映射库中的以下引理刻画：

    Check Fmap.union_comm_of_disjoint : forall h1 h2,
      Fmap.disjoint h1 h2 ->
      h1 \u h2 = h2 \u h1.

    交换律的证明如下。 *)

Lemma hstar_comm : forall H1 H2,
   H1 \* H2 = H2 \* H1.
Proof using.
  (* 利用对称性。 *)
  apply hprop_op_comm.
  (* 展开 [star] 的定义。 *)
  introv (h1&h2&M1&M2&D&U).
  exists h2 h1. subst. splits~.
  (* 利用不交并的交换律。 *)
  { rewrite Fmap.union_comm_of_disjoint; auto. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** 分离合取的结合律 *)

(** 星号结合律的推导略显繁琐。我们需要利用有限映射上并集的结合律，以及关于单个映射与
    两个映射之并集不相交性的引理：

  Check Fmap.union_assoc : forall h1 h2 h3,
    (h1 \u h2) \u h3 = h1 \u (h2 \u h3).

  Check Fmap.disjoint_union_eq_l : forall h1 h2 h3,
      Fmap.disjoint (h2 \u h3) h1
    = (Fmap.disjoint h1 h2 /\ Fmap.disjoint h1 h3).

  Check Fmap.disjoint_union_eq_r : forall h1 h2 h3,
     Fmap.disjoint h1 (h2 \u h3)
   = (Fmap.disjoint h1 h2 /\ Fmap.disjoint h1 h3).
*)

(** **** 练习： 1 star，标准，可选 (hstar_assoc)

    补全星号运算符结合律证明中从右到左的部分。 *)

Lemma hstar_assoc : forall H1 H2 H3,
  (H1 \* H2) \* H3 = H1 \* (H2 \* H3).
Proof using.
  intros. apply hprop_eq. split.
  { intros (h'&h3&M1&M2&D&U). destruct M1 as (h1&h2&M3&M4&D'&U').
    subst h'. rewrite Fmap.disjoint_union_eq_l in D.
    exists h1 (h2 \u h3). splits.
    { apply M3. }
    { exists* h2 h3. }
    { rewrite* @Fmap.disjoint_union_eq_r. }
    { rewrite* @Fmap.union_assoc in U. } }
(* 在这里填写 *) Admitted.

(** [] *)

(** [hempty] 是右单位元的引理，可以由 [hempty] 是左单位元以及交换律导出。 *)

Lemma hstar_hempty_r : forall H,
  H \* \[] = H.
Proof using.
  intros. rewrite hstar_comm. rewrite hstar_hempty_l. auto.
Qed.

(** **** 练习： 1 star，标准，特别有用 (hstar_comm_assoc)

    交换律与结合律可以合并为一条结论，在证明中经常十分方便。 *)

Lemma hstar_comm_assoc : forall H1 H2 H3,
  H1 \* H2 \* H3 = H2 \* H1 \* H3.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 从分离合取中提取纯事实 *)

(** 下方的引理 [hstar_hpure_l] 说明如何从断言中提取纯事实。它断言命题 [(\[P] \* H) h]
    等价于 [P /\ H h]。在后续章节的证明中，该引理同样会被广泛使用。 *)

(** **** 练习： 4 stars，标准，特别有用 (hstar_hpure_l) *)

(** 证明堆 [h] 满足 [\[P] \* H] 当且仅当 [P] 为真且 [h] 满足 [H]。该证明需要用到
    [LibSepFmap.v] 中关于有限映射的两条引理：

    Check Fmap.union_empty_l : forall h,
      Fmap.empty \u h = h.
    Check Fmap.disjoint_empty_l : forall h,
      Fmap.disjoint Fmap.empty h.

    注意，[auto] 可以自动应用 [Fmap.disjoint_empty_l]。

    提示：在证明开头应用 [propositional_extensionality]。 *)

Lemma hstar_hpure_l : forall P H h,
  (\[P] \* H) h = (P /\ H h).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End HpropProofs.

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 堆谓词的等价定义 *)

(** 在此我们暂停一下，讨论基本堆谓词的几种等价替代定义。我们用形如 [H1 = H2] 的等式
    来表达这些等价关系。回顾前文，引理 [hprop_eq] 通过调用谓词外延性使我们能够推导
    这类等式。 *)

(** 空堆谓词 [\[]] 等价于纯事实谓词 [\[True]]。 *)

Lemma hempty_eq_hpure_true :
  \[] = \[True].
Proof using.
  unfold hempty, hpure. apply hprop_eq. intros h. iff Hh.
  { auto. }
  { destruct Hh. auto. }
Qed.

(** 因此，[hempty] 可以用 [hpure] 来定义，即 [hpure True]，写作 [\[True]]。 *)

Definition hempty' : hprop :=
  \[True].

(** 纯事实谓词 [[\P]] 等价于在空堆上对 [P] 的证明进行存在量化，即堆谓词
    [\exists (p:P), \[]]。 *)

Lemma hpure_eq_hexists_proof : forall P,
  \[P] = (\exists (p:P), \[]).
Proof using.
  unfold hempty, hpure, hexists. intros P.
  apply hprop_eq. intros h. iff Hh.
  { destruct Hh as (E&p). exists p. auto. }
  { destruct Hh as (p&E). auto. }
Qed.

(** 因此，[hpure] 可以用 [hexists] 和 [hempty] 来定义，即
    [hexists (fun (p:P) => hempty)]，也可写作 [\exists (p:P), \[]]。事实上，本课程
    其余部分正是这样定义 [hpure] 的。 *)

Definition hpure' (P:Prop) : hprop :=
  \exists (p:P), \[].

(** 尽量减少组合子的数量不仅更加优雅，也能减少证明工作量。我们离不开 [hexists]，因此
    只需在将 [hpure] 还是 [hempty] 视为原始组合子（并将另一个作为派生组合子）之间
    做出选择。谓词 [hempty] 更简单，也显得更为基础。因此，在后续章节中，我们按照上方
    [hpure'] 的定义，用 [hexists] 和 [hempty] 来定义 [hpure]。换言之，我们采用如下
    定义：

  Definition hpure (P:Prop) : hprop :=
    \exists (p:P), \[].
*)

(* ################################################################# *)
(** * 选读材料 *)

(* ================================================================= *)
(** ** 深入理解存在量词的定义 *)

(** 堆谓词 [\exists (n:int), p ~~> (val_int n)] 刻画仅含单个内存单元的状态，该单元
    位于地址 [p]，存储「某个」（未指定的）整数值 [n]。

    Parameter (p:loc).
    Check (\exists (n:int), p ~~> (val_int n)) : hprop.

    作用于 [hprop] 的 [\exists] 与作用于 [Prop] 的 [exists] 类型极为相似。关键区别
    在于，[\exists] 的【见证|Witness】可以依赖于当前堆，而 [exists] 的见证则不能。

    记法 [exists x, P] 代表 [ex (fun x => P)]，其中 [ex] 的类型如下：

    Check ex : forall A : Type, (A -> Prop) -> Prop.

    类似地，[\exists x, H] 代表 [hexists (fun x => H)]，其中 [hexists] 的类型如下：

    Check hexists : forall A : Type, (A -> hprop) -> hprop.
*)

(** [\exists] 的记法直接改编自 [exists]，它支持对任意数量的变量进行量化，定义于
    [Corelib.Init.Logic] 中，如下所示：

    Notation "'exists' x1 .. xn , p" := (ex (fun x1 => .. (ex (fun xn => p)) ..))
      (at level 200, x1 binder, right associativity,
       format "'[' 'exists' '/ ' x1 .. xn , '/ ' p ']'").

    Notation "'\exists' x1 .. xn , H" :=
      (hexists (fun x1 => .. (hexists (fun xn => H)) ..))
      (at level 39, x1 binder, right associativity, H at level 50,
      format "'[' '\exists' '/ '  x1  ..  xn , '/ '  H ']'").
*)

(* ================================================================= *)
(** ** 外延性公理的表述 *)

Module Extensionality.

(** 为建立蕴含式的外延性，我们使用了谓词外延性公理。实际上，该公理可由「函数外延性」
    公理与另一条名为「【命题外延性|Propositional Extensionality】」的公理组合导出。
    「命题外延性」公理断言：逻辑等价（即彼此相互蕴含）的两个命题可以视为相等。 *)

Axiom propositional_extensionality : forall (P Q:Prop),
  (P <-> Q) ->
  P = Q.

(** 如前所述，「函数外延性」公理断言：若两个函数对每个实参都给出相同的结果，则这两个
    函数相等。 *)

Axiom functional_extensionality : forall A B (f g:A->B),
  (forall x, f x = g x) ->
  f = g.

(** **** 练习： 1 star，标准，特别有用 (predicate_extensionality_derived)

    使用 [propositional_extensionality] 和 [functional_extensionality] 导出
    [predicate_extensionality]。 *)

Lemma predicate_extensionality_derived : forall A (P Q:A->Prop),
  (forall x, P x <-> Q x) ->
  P = Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End Extensionality.

(* ================================================================= *)
(** ** 历史注记 *)

(** 在本章中，我们将分离逻辑运算符（特别是「分离合取」运算符）定义为了 Rocq 谓词。
    这种形式化风格称为「【浅嵌入|Shallow Embedding】」。最早的分离逻辑机械化形式化
    便采用了这种风格，包括 [Yu, Hamid, and Shao 2003] (in Bib.v) 在 Rocq 中的工作以及
    [Weber 2004] (in Bib.v) 在 Isabelle/HOL 中的工作。这两项形式化工作完成于分离逻辑提出
    后不久，作者都是熟悉【霍尔逻辑|Hoare Logic】机械化的研究者，他们敏锐地察觉到了
    使用分离合取的潜在优势。 *)

(* 2026-12-06 15:08 *)
