(** * Rel: 关系的性质 *)

(** 本章简短且可选，介绍 Rocq 中二元关系的一些基本定义与若干定理。
    关键定义会在实际用到时（即 _Programming Language Foundations_ 的
    [Smallstep] 一章）再次给出，因此已经熟悉这些概念的读者尽可略读
    或跳过本章。不过，关系也是练习 Rocq 基本推理能力的好题材，在读完
    [IndProp] 一章后接着阅读本章或许会很有帮助。 *)

Set Warnings "-notation-overridden".
From LF Require Export IndProp.

(* ################################################################# *)
(** * 关系 *)

(** 集合 [X] 上的二元【关系|Relation】是由 [X] 的两个元素参数化的一族
    命题，也就是关于 [X] 中元素对的命题。 *)

Definition relation (X: Type) := X -> X -> Prop.

(** 有点令人困惑的是，Rocq 标准库借用了通用术语「relation」来专指这一
    概念的特例。为与标准库保持一致，我们也沿用这一做法。因此从今往后，
    Rocq 标识符 [relation] 总是指某个集合【上】的二元关系（即该集合与
    自身之间的关系）；而在普通数学英语中，「relation」既可指这一特定
    概念，也可指更一般的概念，即任意多个（可能彼此不同的）集合之间的
    关系。具体指哪一种，根据上下文语境总能清楚分辨。 *)

(** [nat] 上的一个关系示例是 [le]，即小于或等于关系，我们通常写作
    [n1 <= n2]。 *)

Print le.
(* ====> Inductive le (n : nat) : nat -> Prop :=
             le_n : n <= n
           | le_S : forall m : nat, n <= m -> n <= S m *)
Check le : nat -> nat -> Prop.
Check le : relation nat.
(** （为什么我们这样写，而不直接写成 [Inductive le : relation nat...] 呢？
    因为我们想把第一个 [nat] 放在 [:] 左侧，这能让 Rocq 为 [<=] 的推理
    生成一条更漂亮的归纳法则。） *)

(* ################################################################# *)
(** * 基本性质 *)

(** 上过本科离散数学课的人都知道，关于一般的关系有很多内容可讲，包括
    给关系分类的方式（如自反、传递等）、能对某类关系普遍证明的定理、
    由已有关系构造新关系的方法，等等。例如…… *)

(* ----------------------------------------------------------------- *)
(** *** 偏函数 *)

(** 若对每个 [x] 至多有一个 [y] 使 [R x y] 成立，则集合 [X] 上的关系
    [R] 是【偏函数|Partial Function】，也就是说，[R x y1] 与 [R x y2]
    一起蕴含 [y1 = y2]。 *)

Definition partial_function {X: Type} (R: relation X) :=
  forall x y1 y2 : X, R x y1 -> R x y2 -> y1 = y2.

(** 例如，[next_nat] 关系就是一个偏函数。 *)
Inductive next_nat : nat -> nat -> Prop :=
  | nn n : next_nat n (S n).

Check next_nat : relation nat.

Theorem next_nat_partial_function :
  partial_function next_nat.
Proof.
  unfold partial_function.
  intros x y1 y2 H1 H2.
  inversion H1. inversion H2.
  reflexivity.  Qed.

(** 然而，数上的 [<=] 关系并非偏函数。（为导出矛盾，假定 [<=] 是
    偏函数。然而由 [0 <= 0] 与 [0 <= 1] 可推出 [0 = 1]，这显然荒谬，
    因此原假定自相矛盾。） *)

Theorem le_not_a_partial_function :
  ~ (partial_function le).
Proof.
  unfold not. unfold partial_function. intros Hc.
  assert (0 = 1) as Nonsense. {
    apply Hc with (x := 0).
    - apply le_n.
    - apply le_S. apply le_n. }
  discriminate Nonsense.   Qed.

(** **** 练习： 2 stars，标准，可选 (total_relation_not_partial_function)

    请证明 [IndProp]（的一道练习）中定义的 [total_relation]
    不是偏函数。 *)

(** 请把 [total_relation] 的定义从你的 [IndProp] 中复制到这里，
    以便本文件能够单独评分。 *)
Inductive total_relation : nat -> nat -> Prop :=
  (* 在这里填写 *)
.

Theorem total_relation_not_partial_function :
  ~ (partial_function total_relation).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (empty_relation_partial_function)

    请证明 [IndProp]（的一道练习）中定义的 [empty_relation]
    是偏函数。 *)

(** 请把 [empty_relation] 的定义从你的 [IndProp] 中复制到这里，
    以便本文件能够单独评分。 *)
Inductive empty_relation : nat -> nat -> Prop :=
  (* 在这里填写 *)
.

Theorem empty_relation_partial_function :
  partial_function empty_relation.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 自反关系 *)

(** 集合 [X] 上的【自反关系|Reflexive Relation】是指 [X] 中每个元素
    都与自身相关的关系。 *)

Definition reflexive {X: Type} (R: relation X) :=
  forall a : X, R a a.

Theorem le_reflexive :
  reflexive le.
Proof.
  unfold reflexive. intros n. apply le_n.  Qed.

(* ----------------------------------------------------------------- *)
(** *** 传递关系 *)

(** 若每当 [R a b] 与 [R b c] 成立时都有 [R a c] 成立，则关系 [R] 是
    【传递关系|Transitive Relation】。 *)

Definition transitive {X: Type} (R: relation X) :=
  forall a b c : X, (R a b) -> (R b c) -> (R a c).

Theorem le_trans :
  transitive le.
Proof.
  intros n m o Hnm Hmo.
  induction Hmo.
  - (* le_n *) apply Hnm.
  - (* le_S *) apply le_S. apply IHHmo.  Qed.

Theorem lt_trans:
  transitive lt.
Proof.
  unfold lt. unfold transitive.
  intros n m o Hnm Hmo.
  apply le_S in Hnm.
  apply le_trans with (a := (S n)) (b := (S m)) (c := o).
  apply Hnm.
  apply Hmo. Qed.

(** **** 练习： 2 stars，标准，可选 (le_trans_hard_way)

    我们也可以不用 [le_trans]，而通过归纳更费力地证明 [lt_trans]。
    请完成这个证明。 *)

Theorem lt_trans' :
  transitive lt.
Proof.
  (* 通过对 [m] 小于 [o] 的证据做归纳来证明。 *)
  unfold lt. unfold transitive.
  intros n m o Hnm Hmo.
  induction Hmo as [| m' Hm'o].
    (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (lt_trans'')

    请再通过对 [o] 做归纳来证明同一结论。 *)

Theorem lt_trans'' :
  transitive lt.
Proof.
  unfold lt. unfold transitive.
  intros n m o Hnm Hmo.
  induction o as [| o'].
  (* 在这里填写 *) Admitted.
(** [] *)

(** 反过来，[le] 的传递性也可用来证明一些日后有用的事实
    （例如下面反对称性的证明）…… *)

Theorem le_Sn_le : forall n m, S n <= m -> n <= m.
Proof.
  intros n m H. apply le_trans with (S n).
  - apply le_S. apply le_n.
  - apply H.
Qed.

(** **** 练习： 1 star，标准，可选 (le_S_n) *)
Theorem le_S_n : forall n m,
  (S n <= S m) -> (n <= m).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (le_Sn_n_inf)

    请给出下列定理的非形式化证明：

    定理：对每个 [n]，[~ (S n <= n)]

    其形式化证明是下方的一道可选练习，但请先尝试不借助形式化证明，
    直接写出非形式化证明。

    证明： *)
    (* 在这里填写

    [] *)

(** **** 练习： 1 star，标准，可选 (le_Sn_n) *)
Theorem le_Sn_n : forall n,
  ~ (S n <= n).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 自反性与传递性是后面章节需要的主要概念。不过，为了在 Rocq 中多练习
    处理关系，我们再来看几个其他常见的概念…… *)

(* ----------------------------------------------------------------- *)
(** *** 对称关系与反对称关系 *)

(** 若 [R a b] 蕴含 [R b a]，则关系 [R] 是【对称关系|Symmetric Relation】。 *)

Definition symmetric {X: Type} (R: relation X) :=
  forall a b : X, (R a b) -> (R b a).

(** **** 练习： 2 stars，标准，可选 (le_not_symmetric) *)
Theorem le_not_symmetric :
  ~ (symmetric le).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 若 [R a b] 与 [R b a] 一起蕴含 [a = b]，则关系 [R] 是
    【反对称关系|Antisymmetric Relation】，也就是说，[R] 中仅有的
    「环」都是平凡的。 *)

Definition antisymmetric {X: Type} (R: relation X) :=
  forall a b : X, (R a b) -> (R b a) -> a = b.

(** **** 练习： 2 stars，标准，可选 (le_antisymmetric) *)
Theorem le_antisymmetric :
  antisymmetric le.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (le_step) *)
Theorem le_step : forall n m p,
  n < m ->
  m <= S p ->
  n <= p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 等价关系 *)

(** 若一个关系自反、对称且传递，则它是【等价关系|Equivalence Relation】。 *)

Definition equivalence {X:Type} (R: relation X) :=
  (reflexive R) /\ (symmetric R) /\ (transitive R).

(* ----------------------------------------------------------------- *)
(** *** 偏序关系与预序 *)

(** 若一个关系自反、【反】对称且传递，则它是【偏序关系|Partial Order】。
    在 Rocq 标准库中，它简称「order」。 *)

Definition order {X:Type} (R: relation X) :=
  (reflexive R) /\ (antisymmetric R) /\ (transitive R).

(** 预序与偏序类似，但不必满足反对称性。 *)

Definition preorder {X:Type} (R: relation X) :=
  (reflexive R) /\ (transitive R).

Theorem le_order :
  order le.
Proof.
  unfold order. split.
    - (* refl *) apply le_reflexive.
    - split.
      + (* antisym *) apply le_antisymmetric.
      + (* transitive. *) apply le_trans.  Qed.

(* ################################################################# *)
(** * 自反传递闭包 *)

(** 关系 [R] 的【自反传递闭包|Reflexive Transitive Closure】是包含 [R]
    且既自反又传递的最小关系。在 Rocq 标准库的 Relations 模块中，
    它的形式化定义如下： *)

Inductive clos_refl_trans {A: Type} (R: relation A) : relation A :=
  | rt_step x y (H : R x y) : clos_refl_trans R x y
  | rt_refl x : clos_refl_trans R x x
  | rt_trans x y z
        (Hxy : clos_refl_trans R x y)
        (Hyz : clos_refl_trans R y z) :
        clos_refl_trans R x z.

(** 例如，[next_nat] 关系的自反传递闭包与 [le] 关系重合。 *)

Theorem next_nat_closure_is_le : forall n m,
  (n <= m) <-> ((clos_refl_trans next_nat) n m).
Proof.
  intros n m. split.
  - (* -> *)
    intro H. induction H.
    + (* le_n *) apply rt_refl.
    + (* le_S *)
      apply rt_trans with m. apply IHle. apply rt_step.
      apply nn.
  - (* <- *)
    intro H. induction H.
    + (* rt_step *) inversion H. apply le_S. apply le_n.
    + (* rt_refl *) apply le_n.
    + (* rt_trans *)
      apply le_trans with y.
      apply IHclos_refl_trans1.
      apply IHclos_refl_trans2. Qed.

(** 上面这个自反传递闭包的定义很自然：它明确指出，[R] 的自反传递闭包
    是包含 [R] 且在自反与传递规则下封闭的最小关系。但事实证明，这个
    定义在证明时并不方便，因为 [rt_trans] 规则的「非确定性」有时会
    导致棘手的归纳。下面这个定义更有用： *)

Inductive clos_refl_trans_1n {A : Type}
                             (R : relation A) (x : A)
                             : A -> Prop :=
  | rt1n_refl : clos_refl_trans_1n R x x
  | rt1n_trans (y z : A)
      (Hxy : R x y) (Hrest : clos_refl_trans_1n R y z) :
      clos_refl_trans_1n R x z.

(** 这个新的自反传递闭包定义把 [rt_step] 与 [rt_trans] 两条规则
    「打包」进了单条步进规则。该规则左侧的前提只使用了一次 [R]，
    因此得到的归纳法则要简单得多。

    在继续之前，我们应当验证这两个定义确实刻画了同一个关系……

    首先，我们证明两条引理，说明 [clos_refl_trans_1n] 模仿了
    [clos_refl_trans] 中那两个「缺失」构造子的行为。 *)

Lemma rsc_R : forall (X:Type) (R:relation X) (x y : X),
  R x y -> clos_refl_trans_1n R x y.
Proof.
  intros X R x y H.
  apply rt1n_trans with y. apply H. apply rt1n_refl.   Qed.

(** **** 练习： 2 stars，标准，可选 (rsc_trans) *)
Lemma rsc_trans :
  forall (X:Type) (R: relation X) (x y z : X),
      clos_refl_trans_1n R x y  ->
      clos_refl_trans_1n R y z ->
      clos_refl_trans_1n R x z.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 然后利用这些结论证明：自反传递闭包的两个定义确实刻画了同一个
    关系。 *)

(** **** 练习： 3 stars，标准，可选 (rtc_rsc_coincide) *)
Theorem rtc_rsc_coincide :
  forall (X:Type) (R: relation X) (x y : X),
    clos_refl_trans R x y <-> clos_refl_trans_1n R x y.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* 2026-12-06 15:03 *)
