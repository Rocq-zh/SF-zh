(** * Himpl: 堆蕴含式 *)

Set Implicit Arguments.
From SLF Require LibSepReference.
From SLF Require Export Hprop.

(* ################################################################# *)
(** * 初读 *)

(** 上一章我们引入了类型 [hprop] 以及该类型上的核心算子：[\[]]、[\[P]]、[p ~~> v]、
    [H1 \* H2]、[Q1 \*+ H2] 和 [\exists x, H]。

    为了陈述【分离逻辑|Separation Logic】的推理规则，我们需要在【堆谓词|Heap Predicate】
    上引入「【蕴含关系|Entailment Relation】」。该关系写作 [H1 ==> H2]，断言任何满足
    [H1] 的【堆|Heap】也都满足 [H2]。我们还需要将【蕴含式|Entailment】推广到
    【后置条件|Postcondition】上，写作 [Q1 ===> Q2]，断言对于任意结果值 [v]，蕴含式
    [Q1 v ==> Q2 v] 都成立。

    [==>] 与 [===>] 这两种蕴含关系均出现在「后果-框架规则」的陈述中，而策略 [xapp]
    正是利用该规则来推理每一次函数调用。这条规则说明了在已知项 [t] 满足【规约|Specification】
    [triple t H1 Q1] 的前提下，如何导出形如 [triple t H Q] 的三元组。这需要满足两个条件：
    第一，【前置条件|Precondition】 [H] 必须能分解为 [H1]（即规约所期望的前置条件）
    与某剩余部分 [H2]；第二，目标后置条件 [Q] 必须是 [Q1]（即规约所断言的后置条件）与
    [H2]（即在项 [t] 求值过程中不受影响的剩余部分）合取的推论。

    该框架规则的形式化陈述如下。

    Lemma triple_conseq_frame : forall H2 H1 Q1 t H Q,
      triple t H1 Q1 ->
      H ==> (H1 \* H2) ->
      (Q1 \*+ H2) ===> Q ->
      triple t H Q.

    本章将介绍：

    - 堆谓词和后置条件上蕴含关系的形式化定义，
    - 刻画蕴含式与星号算子交互的引理，以及
    - 策略 [xsimpl] 和 [xchange] 的特性，它们在实践中处理蕴含式时极为关键。

    前两章已经使用过 [xsimpl] 和 [xchange] 策略。这些策略的具体实现（位于
    [LibSepSimpl.v]）超出本课程范围，但本章将通过示例更深入地探讨它们的功能。

    本章还会使用另一条 TLC 策略来精简证明脚本：[applys] 是 [eapply] 的增强版。
    该策略接受一个引理或假设作为参数，并可附加任意数量的参数，这些参数会按首次匹配原则
    依次填入引理中。换言之，[applys L x y] 等价于带有适当数量下划线的
    [eapply (L _ _ .. _ x _ _ .. _ _ y _ _ ..)]。 *)

(* ================================================================= *)
(** ** 蕴含式的定义 *)

(** 【蕴含关系|Entailment Relationship】 [H1 ==> H2] 断言，任何满足堆谓词 [H1]
    的堆 [h] 也同样满足 [H2]。 *)

Definition himpl (H1 H2:hprop) : Prop :=
  forall (h:heap), H1 h -> H2 h.

Notation "H1 ==> H2" := (himpl H1 H2) (at level 55).

(** 蕴含式具有自反性、传递性与反对称性，因此构成堆谓词上的一个序关系。 *)

Lemma himpl_refl : forall H,
  H ==> H.
Proof using. intros h. hnf. auto. Qed.

Lemma himpl_trans : forall H2 H1 H3,
  (H1 ==> H2) ->
  (H2 ==> H3) ->
  (H1 ==> H3).
Proof using. introv M1 M2. intros h H1h. eauto. Qed.

(** **** 练习： 1 star，标准，可选 (himpl_antisym)

    证明下面关于蕴含式反对称性的引理。提示：使用 [predicate_extensionality]。 *)

Lemma himpl_antisym : forall H1 H2,
  (H1 ==> H2) ->
  (H2 ==> H1) ->
  H1 = H2.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 后置条件的蕴含式 *)

(** 后置条件上的蕴含关系写作 [Q1 ===> Q2]，断言对于任意值 [v]，堆谓词 [Q1 v]
    都蕴含 [Q2 v]。 *)

Definition qimpl (Q1 Q2:val->hprop) : Prop :=
  forall (v:val), Q1 v ==> Q2 v.

Notation "Q1 ===> Q2" := (qimpl Q1 Q2) (at level 55).

(** 换言之，[Q1 ===> Q2] 成立当且仅当对任意值 [v] 和任意堆 [h]，命题 [Q1 v h]
    蕴含 [Q2 v h]。 *)

(** 后置条件上的蕴含式同样构成一个序关系： *)

Lemma qimpl_refl : forall Q,
  Q ===> Q.
Proof using. intros Q v. apply himpl_refl. Qed.

Lemma qimpl_trans : forall Q2 Q1 Q3,
  (Q1 ===> Q2) ->
  (Q2 ===> Q3) ->
  (Q1 ===> Q3).
Proof using. introv M1 M2. intros v. eapply himpl_trans; eauto. Qed.

(** **** 练习： 1 star，标准，可选 (qimpl_antisym)

    证明后置条件上蕴含式的反对称性。提示：利用 [functional_extensionality]。 *)

Lemma qimpl_antisym : forall Q1 Q2,
  (Q1 ===> Q2) ->
  (Q2 ===> Q1) ->
  (Q1 = Q2).
Proof using.  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 蕴含式的框架规则 *)

(** 一条基本性质是星号算子对于蕴含式是【单调|Monotone】的，即若 [H1 ==> H1']，
    则 [(H1 \* H2) ==> (H1' \* H2)]。换言之，可以将任意堆谓词 [H2]「框架化」到
    蕴含式的两侧。

    反过来看，若要证明蕴含关系 [(H1 \* H2) ==> (H1' \* H2)]，我们可以从两侧
    「消去」[H2]。从这个角度看，单调性正是蕴含关系上的一种【框架规则|Frame Rule】。

    由于星号算子满足交换律，只需陈述单调性的左侧版本即可。 *)

Parameter himpl_frame_l : forall H2 H1 H1',
  H1 ==> H1' ->
  (H1 \* H2) ==> (H1' \* H2).

(* ================================================================= *)
(** ** 证明蕴含式的规则 *)

(** 在蕴含式中引入和消去【纯事实|Pure Fact】与【存在量词|Existential Quantifier】
    的规则至关重要。下面依次介绍这些规则。 *)

(** 第一条规则由引理 [himpl_hstar_hpure_r] 刻画。考虑形如 [H ==> (\[P] \* H')]
    的蕴含式。要确立该蕴含式，我们必须证明 [P] 为真且 [H] 蕴含 [H']。 *)

(** **** 练习： 2 stars，标准，特别有用 (himpl_hstar_hpure_r).

    证明规则 [himpl_hstar_hpure_r]。

    提示：回顾 [Hprop] 中的引理 [hstar_hpure_l]，它断言等式
    [(\[P] \* H) h = (P /\ H h)]。 *)

Lemma himpl_hstar_hpure_r : forall (P:Prop) H H',
  P ->
  (H ==> H') ->
  H ==> (\[P] \* H').
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 反之，考虑形如 [(\[P] \* H) ==> H'] 的蕴含式。要确立该蕴含式，我们必须在假定
    [P] 为真的条件下证明 [H] 蕴含 [H']。「蕴含式左侧纯事实的提取规则」刻画了纯事实
    [\[P]] 可以被提取到 Rocq 语境中这一性质，其陈述如下。 *)

(** **** 练习： 2 stars，标准，特别有用 (himpl_hstar_hpure_l).

    证明规则 [himpl_hstar_hpure_l]。 *)

Lemma himpl_hstar_hpure_l : forall (P:Prop) (H H':hprop),
  (P -> H ==> H') ->
  (\[P] \* H) ==> H'.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 考虑形如 [H ==> (\exists x, J x)] 的蕴含式，其中 [x] 具有类型 [A]，[J] 具有类型
    [A->hprop]。要确立该蕴含式，我们必须给出一个 [x] 的值，使得 [H] 蕴含 [J x]。 *)

(** **** 练习： 2 stars，标准，可选 (himpl_hexists_r).

    证明规则 [himpl_hexists_r]。 *)

Lemma himpl_hexists_r : forall A (x:A) H J,
  (H ==> J x) ->
  H ==> (\exists x, J x).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 反之，考虑蕴含式 [(\exists x, (J x)) ==> H]。要确立该蕴含式，必须证明无论 [x]
    取何值，谓词 [J x] 都蕴含 [H]。事实上，前者断言若堆 [h] 对某个 [x] 满足 [J x]，
    则 [h] 满足 [H]；后者同样断言若对某个 [x] 有 [h] 满足 [J x]，则 [h] 满足 [H]。

    「蕴含式左侧存在量词的提取规则」刻画了存在量词可提取到 Rocq 语境中这一性质，
    其陈述如下。（注意观察蕴含式左侧的存在量词如何变成了箭头外部的全称量词。） *)

(** **** 练习： 2 stars，标准，特别有用 (himpl_hexists_l).

    证明规则 [himpl_hexists_l]。 *)

Lemma himpl_hexists_l : forall (A:Type) (H:hprop) (J:A->hprop),
  (forall x, J x ==> H) ->
  (\exists x, J x) ==> H.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 从堆谓词中提取信息 *)

(** 接下来我们通过一个示例展示如何利用蕴含式陈述引理，从而从特定堆谓词中提取信息。
    具体而言，我们证明：从形如 [(p ~~> v1) \* (p ~~> v2)] 的堆谓词（描述两个「不相交」
    却均位于「位置 [p]」的内存单元）中可以推导出矛盾。确实，这样的状态不可能存在。 *)

Lemma hstar_hsingle_same_loc : forall (p:loc) (v1 v2:val),
  (p ~~> v1) \* (p ~~> v2) ==> \[False].

(** 该结论的证明利用了有限映射的一条性质。本质上，将位置 [p] 绑定到某个值的单元素映射，
    其定义域是单元素集合 [\{p}]，因此它不可能与另一个同样绑定位置 [p] 的单元素映射不相交。

    Check disjoint_single_single_same_inv : forall (p:loc) (v1 v2:val),
      Fmap.disjoint (Fmap.single p v1) (Fmap.single p v2) ->
      False.
*)

(** 借助该引理，我们可以通过展开 [hstar] 的定义暴露不相交假设中的矛盾，从而证明
    [hstar_hsingle_same_loc]。 *)

Proof using.
  intros. unfold hsingle. intros h (h1&h2&E1&E2&D&E). false.
  subst. eapply Fmap.disjoint_single_single_same_inv. eapply D.
Qed.

(** 更一般地，在分离逻辑中，形如 [H \* H] 的堆谓词通常都很可疑。在本课程考虑的
    简洁版分离逻辑中，只有三种典型情形下 [H \* H] 才有意义：

       - (1) [H] 是空堆谓词 [\[]]，
       - (2) [H] 是形如 [\[P]] 的纯堆谓词，或
       - (3) [H] 具有 [\exists (H0:hprop), H0] 的形式，它将在 [Affine]
             一章中记作 [\GC]。 *)

(* ----------------------------------------------------------------- *)
(** *** 命名堆的规则 *)

(** 我们用 [= h] 作为 [fun h' => h' = h] 的简写，即仅接受恰好等于 [h] 的堆的
    堆谓词。 *)

(** **** 练习： 3 stars，标准，可选 (hexists_named_eq)

    证明堆谓词 [H] 等价于 [\exists h, \[H h] \* (= h))]。

    提示：一个方向使用 [hexists_intro] 和 [hstar_hpure_l]；另一个方向使用提取规则
    [himpl_hexists_l] 和 [himpl_hstar_hpure_l]。 *)

Lemma hexists_named_eq : forall H,
  H = (\exists h, \[H h] \* (= h)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** [xsimpl] 策略 *)

(** 手动化简蕴含式极为繁琐。幸运的是，我们可以借助专用的 Rocq 策略将其自动化。
    这个名为 [xsimpl] 的策略作用于蕴含式，并执行以下三步流程：

    - 从左侧提取纯事实与存在量词；
    - 使用 Rocq 的【归一变量|Unification Variable】或用户提供的提示来实例化右侧的
      存在量词（细节见下文）；
    - 消去同时出现在左右两侧的谓词；某些 Rocq 归一变量可能会在此过程中被实例化。

    接下来的各小节将详细说明并演示这些步骤。 *)

(** 为了使 [xsimpl] 策略可用，我们在模块 [XsimplTactic] 划定的作用域内导入
    [LibSepReference]。这样一来，分离逻辑算子与蕴含式便指向 [LibSepReference]
    中的定义。这些定义与 [Hprop] 及本章前文给出的定义本质上相同。 *)

Module XsimplTactic.
Import LibSepReference.

(* ----------------------------------------------------------------- *)
(** *** [xsimpl] 从左侧提取纯事实与量词 *)

(** [xsimpl] 的第一项特性是将左侧的纯事实与存在量词提取到 Rocq 语境中。

    在下面的示例中，纯事实 [n > 0] 出现在左侧。调用 [xsimpl] 后，该纯事实会转化为
    一个假设，可以用名称引入到 Rocq 语境里。 *)

Lemma xsimpl_demo_lhs_hpure : forall H1 H2 H3 H4 (n:int),
  H1 \* H2 \* \[n > 0] \* H3 ==> H4.
Proof using.
  intros. xsimpl. intros Hn.
Abort.

(** 若左侧包含矛盾（例如纯事实 [False]），[xsimpl] 会直接解决该目标。 *)

Lemma xsimpl_demo_lhs_hpure : forall H1 H2 H3 H4,
  H1 \* H2 \* \[False] \* H3 ==> H4.
Proof using.
  intros. xsimpl.
Qed.

(** [xsimpl] 策略还会从左侧提取存在量词，将它们转化为蕴含关系外部的全称量化变量。 *)

Lemma xsimpl_demo_lhs_hexists : forall H1 H2 H3 H4 (p:loc),
  H1 \* \exists (n:int), (p ~~> n \* H2) \* H3 ==> H4.
Proof using.
  intros. xsimpl. intros n.
Abort.

(** 单次调用 [xsimpl] 即可从左侧提取【所有】纯事实与量词。 *)

Lemma xsimpl_demo_lhs_several : forall H1 H2 H3 H4 (p q:loc),
  H1 \* \exists (n:int), (p ~~> n \* \[n > 0] \* H2) \* \[p <> q] \* H3 ==> H4.
Proof using.
  intros. xsimpl. intros n Hn Hp.
Abort.

(* ----------------------------------------------------------------- *)
(** *** [xsimpl] 消去左右两侧的堆谓词 *)

(** [xsimpl] 的第二项特性是消去同时出现在蕴含式两侧的相同堆谓词。

    在下面的示例中，[H2] 同时出现在两侧，因此被 [xsimpl] 消去。 *)

Lemma xsimpl_demo_cancel_one : forall H1 H2 H3 H4 H5 H6 H7,
  H1 \* H2 \* H3 \* H4 ==> H5 \* H6 \* H2 \* H7.
Proof using.
  intros. xsimpl.
Abort.

(** 实际上，[xsimpl] 会消去它能识别出的【所有】同时出现在两侧的堆谓词。在下面的
    示例中，[H2]、[H3] 和 [H4] 都会被消去。 *)

Lemma xsimpl_demo_cancel_many : forall H1 H2 H3 H4 H5,
  H1 \* H2 \* H3 \* H4 ==> H4 \* H3 \* H5 \* H2.
Proof using.
  intros. xsimpl.
Abort.

(** 若所有堆谓词片段都被消去，剩余的证明义务便是 [\[] ==> \[]]。此时，[xsimpl]
    会自动调用蕴含式的自反性来解决该目标。 *)

Lemma xsimpl_demo_cancel_all : forall H1 H2 H3 H4,
  H1 \* H2 \* H3 \* H4 ==> H4 \* H3 \* H1 \* H2.
Proof using.
  intros. xsimpl.
Qed.

(* ----------------------------------------------------------------- *)
(** *** [xsimpl] 实例化右侧的纯事实与量词 *)

(** [xsimpl] 的第三项特性是将右侧的纯事实提取为单独的子目标，并实例化右侧的存在量词。

    我们先来演示它如何处理纯事实。在下面的示例中，事实 [n > 0] 被拆分为了一个独立的
    子目标。 *)

Lemma xsimpl_demo_rhs_hpure : forall H1 H2 H3 (n:int),
  H1 ==> H2 \* \[n > 0] \* H3.
Proof using.
  intros. xsimpl.
Abort.

(** 当在右侧遇到存在量词时，[xsimpl] 策略会引入一个带问号的归一变量，即 Rocq 术语中
    的「evar」（【存在性变量|Existential Variable】）。这里，[xsimpl] 将
    [\exists n, .. p ~~> n ..] 转化为 [.. p ~~> ?Goal ..]，其中 [?Goal] 就是该 evar。 *)

Lemma xsimpl_demo_rhs_hexists : forall H1 H2 H3 H4 (p:loc),
  H1 ==> H2 \* \exists (n:int), (p ~~> n \* H3) \* H4.
Proof using.
  intros. xsimpl.
(** 命令 [Show Existentials] 的输出会显示 [Existential 1]，名为 [?Goal]，类型为
    [int]。这个「evar」对应于赋给存在量化变量 [n] 的值。 *)
Abort.

(** 该「evar」通常会在随后的消去步骤中被实例化。例如，在下面的例子中，[xsimpl] 先将
    存在量化变量 [n] 实例化为 [?Goal]，再将右侧的 [p ~~> ?Goal] 与左侧的 [p ~~> 3]
    消去，从而把 [?Goal] 与 [3] 归一。因此，这个「evar」[?Goal] 根本不会显现出来。 *)

Lemma xsimpl_demo_rhs_hexists_unify : forall H1 H2 H3 H4 (p:loc),
  H1 \* (p ~~> 3) ==> H2 \* \exists (n:int), (p ~~> n \* H3) \* H4.
Proof using.
  intros. xsimpl.
Abort.

(** 只有当同一变量在蕴含式中另有出现时，才能观察到「evar」的实例化结果。在下一个
    细化前例的示例中，注意观察右侧出现的断言 [n > 0] 如何变成证明义务 [3 > 0]。
    这是因为当 [p ~~> n] 与 [p ~~> 3] 消去时，[n] 与 [3] 完成了归一。 *)

Lemma xsimpl_demo_rhs_hexists_unify_view : forall H1 H2 H4 (p:loc),
  H1 \* (p ~~> 3) ==> H2 \* \exists (n:int), (p ~~> n \* \[n > 0]) \* H4.
Proof using.
  intros. xsimpl.
Abort.

(** 在实践中，大多数情况下 [xsimpl] 会实例化右侧的存在量词，然后消除蕴含式的剩余部分。
    下面是两个典型示例。 *)

Lemma xsimpl_demo_rhs_exists_solved_1 : forall (p:loc),
  p ~~> 3 ==>
  \exists (n:int), p ~~> n.
Proof using. xsimpl. Qed.

Lemma xsimpl_demo_rhs_exists_solved_2 : forall (p q:loc),
  p ~~> 3 \* q ~~> 3 ==>
  \exists (n:int), p ~~> n \* q ~~> n.
Proof using. xsimpl. Qed.

(** 在某些情形下，可能需要显式提供一个值来实例化右侧出现的存在量词。[xsimpl] 策略
    接受参数，并按首次匹配原则用它们实例化存在量词，语法为 [xsimpl v1 .. vn]。 *)

Lemma xsimpl_demo_rhs_hints : forall H1 (p q:loc),
  H1 ==> \exists (n m:int), (p ~~> n \* q ~~> m).
Proof using.
  intros. xsimpl 8 9.
Abort.

(** 若两个存在量词量化的是相同类型的变量，可以通过将特殊值 [__] 作为 [xsimpl] 的
    第一个参数，从而只为第二个量词提供值。下面的示例展示了对于形如 [\exists n m, ...]
    的右侧，策略 [xsimpl __ 9] 会将 [m] 实例化为 [9]，同时把 [n] 保留为未解析的 evar。 *)

Lemma xsimpl_demo_rhs_hints_evar : forall H1 (p q:loc),
  H1 ==> \exists (n m:int), (p ~~> n \* q ~~> m).
Proof using.
  intros. xsimpl __ 9.
Abort.

(* ----------------------------------------------------------------- *)
(** *** [xsimpl] 用于后置条件间的蕴含式 *)

(** 策略 [xsimpl] 也适用于形如 [Q1 ===> Q2] 的目标。

    对于此类目标，它会先展开 [===>] 的定义以暴露形如 [==>] 的蕴含式，然后调用
    [xsimpl] 策略。 *)

Lemma qimpl_example_1 : forall (Q1 Q2:val->hprop) (H2 H3:hprop),
  Q1 \*+ H2 ===> Q2 \*+ H2 \*+ H3.
Proof using. intros. xsimpl. intros r. Abort.

(* ----------------------------------------------------------------- *)
(** *** 示例：使用 [xpull] 和 [xsimpl] 证明蕴含式 *)

(** [xpull] 策略是 [xsimpl] 的受限版本：它只处理蕴含式的左侧，而不触及右侧。换言之，
    [xpull] 仅执行 [xsimpl] 前一半的工作。 *)

Lemma xpull_example_1 : forall (p:loc),
  \exists (n:int), p ~~> n ==>
  \exists (m:int), p ~~> (m + 1).
Proof using.
  intros. xpull.
Abort.

Lemma xpull_example_2 : forall (H:hprop),
  \[False] ==> H.
Proof using. xpull. Qed.

(** 下一个示例展示了一种有趣的场景：直接调用 [xsimpl] 会产生棘手的目标，因此必须
    使用 [xpull]。该示例涉及对蕴含式右侧存在量词的非平凡实例化，但在提取左侧出现的
    存在量词之前，我们无法向 [xsimpl] 提供显式提示。示例如下。 *)

Lemma xpull_example_3 : forall (p:loc),
  (\exists (n:int), p ~~> n) ==>
  (\exists (m:int), p ~~> (m + 1)).
Proof using.
  intros.
  (* xsimpl.

    此处调用 [xsimpl] 会留下目标 [forall x, x = ?Goal + 1]。从技术上讲该命题是可证的，
    因为 [?Goal] 可以实例化为 [x - 1]。然而，消除这种包含依赖于绑定变量 [x] 的 Rocq
    元变量 [?Goal] 的证明义务，既别扭又不切实际。

    解决此类蕴含式的正确做法是先将 [\exists n] 提取到语境中，再使用 [xsimpl (n-1)]
    提示 [xsimpl] 将 [m] 实例化为 [n-1]。 *)
  xpull. intros n. xsimpl (n-1). math.
Qed.

(* ================================================================= *)
(** ** [xchange] 策略 *)

(** 策略 [xchange] 之于蕴含式，犹如 [rewrite] 之于等式。

    假定有一个形如 [H1 \* H2 \* H3 ==> H4] 的蕴含式目标，以及一条蕴含式假设 [M]
    （例如 [H2 ==> H2']）。那么 [xchange M] 会将目标转化为 [H1 \* H2' \* H3 ==> H4]，
    即把 [H2] 替换为 [H2']。 *)

Lemma xchange_demo_base : forall H1 H2 H2' H3 H4,
  H2 ==> H2' ->
  H1 \* H2 \* H3 ==> H4.
Proof using.
  introv M. xchange M.
  (* 注意新生成的项会出现在最前面 *)
Abort.

(** [xchange] 策略也可以接受等式作为参数：[xchange M] 沿从左到右的方向使用等式 [M]，
    而 [xchange <- M] 则沿从右到左的方向使用它。 *)

Lemma xchange_demo_eq : forall H1 H2 H3 H4 H5,
  H1 \* H3 = H5 ->
  H1 \* H2 \* H3 ==> H4.
Proof using.
  introv M. xchange M.
  xchange <- M.
Abort.

(** 只要结论是等式或蕴含式，策略 [xchange M] 也可以接受带全称量词的引理或假设 [M]。
    此时，[xchange M] 会在尝试替换之前先实例化 [M]。 *)

Lemma xchange_demo_inst : forall H1 (J J':int->hprop) H3 H4,
  (forall n, J n = J' (n+1)) ->
  H1 \* J 3 \* H3 ==> H4.
Proof using.
  introv M. xchange M.
Abort.

(* ================================================================= *)
(** ** 辨别真假蕴含式 *)

(** 小测验：判断下面的每个蕴含式是真是假（无需编写 Rocq 证明）。答案见后文。 *)

Module EntailmentQuiz.

Implicit Types p q : loc.
Implicit Types n m : int.

Parameter case_study_1 : forall p q,
      p ~~> 3 \* q ~~> 4
  ==> q ~~> 4 \* p ~~> 3.

Parameter case_study_2 : forall p q,
      p ~~> 3
  ==> q ~~> 4 \* p ~~> 3.

Parameter case_study_3 : forall p q,
      q ~~> 4 \* p ~~> 3
  ==> p ~~> 3.

Parameter case_study_4 : forall p q,
      \[False] \* p ~~> 3
  ==> p ~~> 4 \* q ~~> 4.

Parameter case_study_5 : forall p q,
      p ~~> 3 \* q ~~> 4
  ==> \[False].

Parameter case_study_6 : forall p,
      p ~~> 3 \* p ~~> 4
  ==> \[False].

Parameter case_study_7 : forall p,
      p ~~> 3 \* p ~~> 3
  ==> \[False].

Parameter case_study_8 : forall p,
      p ~~> 3
  ==> \exists n, p ~~> n.

Parameter case_study_9 : forall p,
      exists n, p ~~> n
  ==> p ~~> 3.

Parameter case_study_10 : forall p,
      \exists n, p ~~> n \* \[n > 0]
  ==> \exists n, \[n > 1] \* p ~~> (n-1).

Parameter case_study_11 : forall p q,
      p ~~> 3 \* q ~~> 3
  ==> \exists n, p ~~> n \* q ~~> n.

Parameter case_study_12 : forall p n,
      p ~~> n \* \[n > 0] \* \[n < 0]
  ==> p ~~> n \* p ~~> n.

End EntailmentQuiz.

Module EntailmentQuizAnswers.

(** 测验答案如下。

    1. 真，由交换律可得。

    2. 假，因为一个内存单元无法蕴含两个内存单元。

    3. 假，因为两个内存单元无法蕴含一个内存单元。

    4. 真，因为 \[False] 蕴含任何断言。

    5. 假，因为可满足的堆谓词无法蕴含 \[False]。

    6. 真，因为一个内存单元不能与自身做星号合取。

    7. 真，因为一个内存单元不能与自身做星号合取。

    8. 真，将 [n] 实例化为 [3] 即可。

    9. 假，因为 [n] 可以取 [3] 以外的值。

    10. 真，对于左侧的 [n]，将右侧的 [n] 实例化为 [n+1] 即可。

    11. 真，将 [n] 实例化为 [3] 即可。

    12. 真，因为它等价于 [\[False] ==> \[False]]。

    下列真命题使用 [xsimpl] 策略给出的证明见下文。 *)

Implicit Types p q : loc.
Implicit Types n m : int.

Lemma case_study_1 : forall p q,
      p ~~> 3 \* q ~~> 4
  ==> q ~~> 4 \* p ~~> 3.
Proof using. xsimpl. Qed.

Lemma case_study_4 : forall p q,
      \[False] \* p ~~> 3
  ==> p ~~> 4 \* q ~~> 4.
Proof using. xsimpl. Qed.

Lemma case_study_6 : forall p,
      p ~~> 3 \* p ~~> 4
  ==> \[False].
Proof using. intros. xchange (hstar_hsingle_same_loc p). Qed.

Lemma case_study_7 : forall p,
      p ~~> 3 \* p ~~> 3
  ==> \[False].
Proof using. intros. xchange (hstar_hsingle_same_loc p). Qed.

Lemma case_study_8 : forall p,
      p ~~> 3
  ==> \exists n, p ~~> n.
Proof using. xsimpl. Qed.

Lemma case_study_10 : forall p,
      \exists n, p ~~> n \* \[n > 0]
  ==> \exists n, \[n > 1] \* p ~~> (n-1).
Proof using.
  intros. xpull. intros n Hn. xsimpl (n+1).
  math. math.
Qed.

Lemma case_study_11 : forall p q,
      p ~~> 3 \* q ~~> 3
  ==> \exists n, p ~~> n \* q ~~> n.
Proof using. xsimpl. Qed.

Lemma case_study_12 : forall p n,
  p ~~> n \* \[n > 0] \* \[n < 0] ==> p ~~> n \* p ~~> n.
Proof using. intros. xsimpl. intros Hn1 Hn2. false. math. Qed.

End EntailmentQuizAnswers.

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 手动证明蕴含式 *)

Module EntailmentProofs.
Implicit Types p : loc.
Implicit Types n : int.

(** 手动证明蕴含式通常十分繁琐。正因如此，大多数基于分离逻辑的框架都提供了自动化
    化简蕴含式的策略；在本课程中，这个策略名为 [xsimpl]。为了充分体会化简策略带来的
    便利，并更好地理解其内部工作原理，亲手完成几个蕴含式的证明非常有益。 *)

(** **** 练习： 3 stars，标准，可选 (himpl_example_1)

    证明下面的蕴含式示例。提示：利用 [hstar_comm]、[hstar_assoc] 或将二者结合的
    [hstar_comm_assoc]，再利用 [himpl_frame_l] 或 [himpl_frame_r] 消去匹配的片段。 *)

Lemma himpl_example_1 : forall p1 p2 p3 p4,
      p1 ~~> 6 \* p2 ~~> 7 \* p3 ~~> 8 \* p4 ~~> 9
  ==> p4 ~~> 9 \* p3 ~~> 8 \* p2 ~~> 7 \* p1 ~~> 6.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (himpl_example_2)

    证明下面的蕴含式示例。提示：将纯事实移至蕴含式左侧的开头后，使用
    [himpl_hstar_hpure_l] 将其提取出来。算术不等式可使用 [math] 策略求解。 *)

Lemma himpl_example_2 : forall p1 p2 p3 n,
      p1 ~~> 6 \* \[n > 0] \* p2 ~~> 7 \* \[n < 0]
  ==> p3 ~~> 8.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (himpl_example_3)

    证明下面的蕴含式示例。提示：使用 [himpl_hexists_r]、[himpl_hexists_l]、
    [himpl_hstar_hpure_l] 和/或 [himpl_hstar_hpure_r] 处理纯事实与量词。TLC 策略
    [math_rewrite (n+1-1 = n)] 在此处也会有所帮助。 *)

Lemma himpl_example_3 : forall p,
      \exists n, p ~~> n \* \[n > 0]
  ==> \exists n, \[n > 1] \* p ~~> (n-1).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End EntailmentProofs.

(* ================================================================= *)
(** ** [xchange] 策略的内部原理 *)

(** [xchange] 策略是如何工作的？考虑形如 [H ==> H'] 的目标，并假定以类型为
    [H1 ==> H1'] 的假设作为参数调用 [xchange]。它会尝试将 [H] 分解为 [H1] 与 [H]
    的其余部分（记为 [H2]）的星号合取。若成功，则目标 [H ==> H'] 可改写为
    [H1 \* H2 ==> H']。为了利用假设 [H1 ==> H1']，该策略应当将目标替换为蕴含式
    [H1' \* H2 ==> H']。下面的引理模拟了这一推理过程。 *)

(** **** 练习： 2 stars，标准，特别有用 (xchange_lemma)

    不使用 [xchange] 证明以下引理。 *)

Lemma xchange_lemma : forall H1 H1' H H' H2,
  H1 ==> H1' ->
  H ==> H1 \* H2 ->
  H1' \* H2 ==> H' ->
  H ==> H'.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End XsimplTactic.

(* ################################################################# *)
(** * 选读材料 *)

(* ================================================================= *)
(** ** 蕴含式规则的证明 *)

(** 接下来我们展示确立分离逻辑算子若干基本性质的详细证明。所有这些结论都必须在不借助
    [xsimpl] 的情况下证明，因为 [xsimpl] 自身的实现正依赖于这些性质。

    我们从最容易证明的框架性质开始。 *)

Module EntailmentRulesProofs.

(** **** 练习： 1 star，标准，特别有用 (himpl_frame_l)

    证明蕴含式的框架性质。提示：展开 [hstar] 的定义。 *)

Lemma himpl_frame_l : forall H2 H1 H1',
  H1 ==> H1' ->
  (H1 \* H2) ==> (H1' \* H2).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 引理 [himpl_frame_l] 有两个有用的推论，如下所示。 *)

(** **** 练习： 1 star，标准，特别有用 (himpl_frame_r)

    证明 [himpl_frame_r]，它是 [himpl_frame_l] 的对称版本。 *)

Lemma himpl_frame_r : forall H1 H2 H2',
  H2 ==> H2' ->
  (H1 \* H2) ==> (H1 \* H2').
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，特别有用 (himpl_frame_lr)

    星号算子关于蕴含式的单调性也可以以对称的形式陈述，如下所示。证明该结论。提示：
    利用蕴含式的传递性（[himpl_trans]）以及前两道练习中的非对称单调性结论。 *)

Lemma himpl_frame_lr : forall H1 H1' H2 H2',
  H1 ==> H1' ->
  H2 ==> H2' ->
  (H1 \* H2) ==> (H1' \* H2').
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End EntailmentRulesProofs.

(* ================================================================= *)
(** ** 历史注记 *)

(* 2026-12-06 15:08 *)
