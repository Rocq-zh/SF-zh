(** * StlcProp: STLC 的性质 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From PLF Require Import Maps.
From PLF Require Import Types.
From PLF Require Import Stlc.
From PLF Require Import Smallstep.
Set Default Goal Selector "!".
Module STLCProp.
Import STLC.

(** 本章中，我们发展【简单类型 Lambda-演算|Simply Typed Lambda Calculus】
    的基础理论，特别是【类型可靠性定理|Type Safety Theorem】。 *)

(* ################################################################# *)
(** * 典范形式 *)

(** 正如我们在 [Types] 一章中针对那个非常简单的语言所见，
    确立归约与类型基本性质的第一步，是确定每个类型所属的
    可能【典范形式|Canonical Forms】（即【良型|Well-Typed】的值）。
    对 [Bool] 而言，它们再次是布尔值 [true] 与 [false]；
    对【箭头类型|Arrow Types】而言，它们是 lambda-抽象。 *)

(** 形式化地，我们只需对不仅良型而且是【闭合|Closed】的项
    需要这些引理，即在空语境中良型的项。 *)

Lemma canonical_forms_bool : forall t,
  <{ empty |-- t \in Bool }> ->
  value t ->
  (t = <{true}>) \/ (t = <{false}>).
Proof.
  intros t HT HVal.
  destruct HVal; auto.
  inversion HT.
Qed.

Lemma canonical_forms_fun : forall t T1 T2,
  <{ empty |-- t \in T1 -> T2 }> ->
  value t ->
  exists x u, t = <{\x:T1, u}>.
Proof.
  intros t T1 T2 HT HVal.
  destruct HVal as [x ? t1| |] ; inversion HT; subst.
  exists x, t1. reflexivity.
Qed.

(* ################################################################# *)
(** * 可进性 *)

(** 【可进性|Progress】定理告诉我们，闭合且良型的项不会
    卡住：一个良型的项要么是值，要么可以走一步归约。
    该证明是 [Types] 一章中所见可进性证明的相对直接的扩展。
    我们先用英文给出证明，再给出形式化版本。 *)

Theorem progress : forall t T,
  <{ empty |-- t \in T }> ->
  value t \/ exists t', t --> t'.

(** 【证明】：对 [|-- t \in T] 的【导出式|Derivation】作【归纳|Induction】。

    - 导出式的最后一条规则不可能是 [T_Var]，因为变量在空语境中
      永远不会良型。

    - [T_True]、[T_False] 与 [T_Abs] 各情况是平凡的，因为在每种
      情况中，检查规则即可看出 [t] 是值。

    - 若导出式的最后一条规则是 [T_App]，则 [t] 对某个 [t1] 与
      [t2] 具有形式 [t1 t2]，其中对某个类型 [T2] 有
      [|-- t1 \in T2 -> T] 且 [|-- t2 \in T2]。第一个子导出式的
      【归纳假设|Induction Hypothesis】指出：要么 [t1] 是值，
      要么它可以走一步归约。

        - 若 [t1] 是值，则考虑 [t2]；由第二个子导出式的归纳假设，
          [t2] 也必须要么是值，要么走一步。

            - 假设 [t2] 是值。由于 [t1] 是具有箭头类型的值，
              它必是 lambda-抽象；因此 [t1 t2] 可由 [ST_AppAbs]
              走一步。

            - 否则，[t2] 可以走一步，于是由 [ST_App2]，[t1 t2]
              也可以走一步。

        - 若 [t1] 可以走一步，则由 [ST_App1]，[t1 t2] 也可以。

    - 若导出式的最后一条规则是 [T_If]，则
      [t = if t1 then t2 else t3]，其中 [t1] 具有类型 [Bool]。
      第一个归纳假设指出 [t1] 要么是值，要么走一步。

        - 若 [t1] 是值，则由于它具有类型 [Bool]，它必是 [true]
          或 [false]。若为 [true]，则 [t] 归约到 [t2]；
          否则归约到 [t3]。

        - 否则，[t1] 走一步，因此 [t] 也走一步（由 [ST_If]）。 *)
Proof with eauto.
  intros t T Ht.
  remember empty as Gamma.
  induction Ht; subst Gamma; auto.
  (* auto 解决 t 为值的全部三种情况 *)
  - (* T_Var *)
    (* 矛盾：变量在空语境中不能被定型 *)
    discriminate H.

  - (* T_App *)
    (* [t] = [t1 t2]。按 [t1] 是值还是归约来分情况…… *)
    right. destruct IHHt1...
    + (* t1 is a value *)
      destruct IHHt2...
      * (* t2 is also a value *)
        eapply canonical_forms_fun in Ht1; [|assumption].
        destruct Ht1 as [x [t0 H1]]. subst.
        exists (<{ [x:=t2]t0 }>)...
      * (* t2 steps *)
        destruct H0 as [t2' Hstp]. exists (<{t1 t2'}>)...

    + (* t1 steps *)
      destruct H as [t1' Hstp]. exists (<{t1' t2}>)...

  - (* T_If *)
    right. destruct IHHt1...

    + (* t1 is a value *)
      destruct (canonical_forms_bool t1); subst; eauto.

    + (* t1 also steps *)
      destruct H as [t1' Hstp]. exists <{if t1' then t2 else t3}>...
Qed.

(** **** Exercise: 3 stars, advanced (progress_from_term_ind)

    说明可进性也可以通过对项归纳来证明，
    而非对定型导出式归纳。 *)

Theorem progress' : forall t T,
     <{ empty |-- t \in T }> ->
     value t \/ exists t', t --> t'.
Proof.
  intros t.
  induction t; intros T Ht; auto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 保型性 *)

(** 类型可靠性的另一半是归约过程中【保型性|Preservation】。
    对这一部分，我们需要发展一些处理变量与替换的技术工具。
    从上到下（从我们实际关心的高层性质，到较有趣证明的各情况
    所需的最底层技术引理），脉络如下：

      - 【保型性定理|Preservation Theorem】通过对定型导出式归纳、
        并对步进关系做【分类讨论|Case Analysis】来证明，
        与我们在 [Types] 一章中所做的基本相同。
        显著不同的是 [ST_AppAbs] 规则的情况，其定义用到了
        替换运算。要看出该步保持定型，我们需要知道替换本身
        也保持定型。于是我们证明一个……

      - 【替换引理|Substitution Lemma】，它指出：在项 [t] 中把
        变量 [x] 替换为（闭合且良型的）项 [s]，保持 [t] 的类型。
        证明对 [t] 的形式作归纳，并需要考察替换定义中的所有
        不同情况。这一次，在变量情况中，我们发现需要从
        项 [s] 在空语境中具有类型 S 这一事实，推导出 [s]
        在每个语境中都具有类型 S。为此我们证明一个……

      - 【弱化|Weakening】引理，表明定型在对语境 [Gamma]
        做「扩展」下得以保持。

   不过，为了让 Rocq 满意，我们需要以相反的顺序把故事形式化，
   从弱化开始…… *)

(* ================================================================= *)
(** ** 弱化引理 *)

(** 首先，我们证明定型在对语境 [Gamma] 做「扩展」下得以保持。
    （回忆 Maps.v 中 "includedin" 的定义。） *)

Lemma weakening : forall Gamma Gamma' t T,
     includedin Gamma Gamma' ->
     <{ Gamma  |-- t \in T }>  ->
     <{ Gamma' |-- t \in T }>.
Proof.
  intros Gamma Gamma' t T H Ht.
  generalize dependent Gamma'.
  induction Ht; eauto using includedin_update.
Qed.

(** 下面这个简单的推论才是我们实际需要的。 *)

Lemma weakening_empty : forall Gamma t T,
     <{ empty |-- t \in T }> ->
     <{ Gamma |-- t \in T }>.
Proof.
  intros Gamma t T.
  eapply weakening.
  discriminate.
Qed.

(* ================================================================= *)
(** ** 替换引理 *)

(** 现在我们来到「归约保持类型」这一证明的概念核心，
    即【替换】保持类型这一观察。 *)

(** 形式化地，所谓【替换引理|Substitution Lemma】说的是：
    假设我们有一个带自由变量 [x] 的项 [t]，并且我们已在假设
    [x] 具有某个类型 [U] 的条件下为 [t] 赋予了类型 [T]。
    再假设我们还有另一个项 [v]，并且已证明 [v] 具有类型 [U]。
    那么，由于 [v] 满足我们在定型 [t] 时对 [x] 做出的假设，
    我们可以把 [v] 替换到 [t] 中 [x] 的每次出现处，
    得到一个仍具有类型 [T] 的新项。 *)

Lemma substitution_preserves_typing : forall Gamma x U t v T,
  <{ x |-> U ; Gamma |-- t \in T }> ->
  <{ empty |-- v \in U }>  ->
  <{ Gamma |-- [x:=v]t \in T }>.

(** 替换引理可以看作某种「交换性质」。直观地说，
    它表明替换与定型可以以任一顺序进行：我们可以先在
    合适的语境下分别为项 [t] 与 [v] 赋予类型，再用替换
    把它们组合起来；也可以先替换，再为 [ [x:=v] t ]
    赋予类型；两种方式结果相同。

    【证明】：我们对 [t] 归纳地证明：对所有 [T] 与 [Gamma]，
    若 [x|->U; Gamma |-- t \in T] 且 [|-- v \in U]，
    则 [Gamma |-- [x:=v]t \in T]。

      - 若 [t] 是变量，有两种情况要考虑，取决于 [t] 是 [x]
        还是别的变量。

          - 若 [t = x]，则由 [x|->U; Gamma |-- x \in T]
            可得 [U = T]。在假设 [v] 在空语境中具有类型
            [U = T] 的条件下，我们必须表明 [[x:=v]x = v]
            在 [Gamma] 下具有类型 [T]。这由弱化引理可得。

          - 若 [t] 是不等于 [x] 的某个变量 [y]，我们只需注意：
            [y] 在 [x|->U; Gamma] 下与在 [Gamma] 下
            具有相同的类型。

      - 若 [t] 是抽象 [\y:S, t0]，则 [T = S->T1]，且归纳假设
        对所有 [Gamma'] 与 [T0] 告诉我们：若
        [x|->U; Gamma' |-- t0 \in T0]，则
        [Gamma' |-- [x:=v]t0 \in T0]。此外，检查定型规则可知
        必有 [y|->S; x|->U; Gamma |-- t0 \in T1]。

        结论中的替换在 [x] 与 [y] 是否为同一变量时表现不同。

        首先，假设 [x = y]。则由替换的定义，
        [[x:=v]t = t]，于是我们只需表明 [Gamma |-- t \in T]。
        使用 [T_Abs]，我们需要表明 [y|->S; Gamma |-- t0 \in T1]。
        但我们知道 [y|->S; x|->U; Gamma |-- t0 \in T1]，
        且因 [x = y] 该断言成立。

        其次，假设 [x <> y]。再次使用 [T_Abs]，我们需要表明
        [y|->S; Gamma |-- [x:=v]t0 \in T1]。由于 [x <> y]，
        我们有 [y|->S; x|->U; Gamma = x|->U; y|->S; Gamma]。
        于是我们有 [x|->U; y|->S; Gamma |-- t0 \in T1]。
        然后归纳假设适用（取 [Gamma' = y|->S; Gamma]），
        给出 [y|->S; Gamma |-- [x:=v]t0 \in T1]，符合要求。

      - 若 [t] 是应用 [t1 t2]，结果可直接由替换定义与
        归纳假设得出。

      - 其余情况与应用情况类似。 *)

Proof.
  intros Gamma x U t v T Ht Hv.
  generalize dependent Gamma. generalize dependent T.
  induction t; intros T Gamma H;
  (* 每种情况中，我们都想得到 H 的导出式 *)
    inversion H; clear H; subst; simpl; eauto.
  - (* var *)
    rename s into y. destruct (eqb_spec x y); subst.
    + (* x=y *)
      rewrite update_eq in H2.
      injection H2 as H2; subst.
      apply weakening_empty. assumption.
    + (* x<>y *)
      apply T_Var. rewrite update_neq in H2; auto.
  - (* abs *)
    rename s into y, t into S.
    destruct (eqb_spec x y); subst; apply T_Abs.
    + (* x=y *)
      rewrite update_shadow in H5. assumption.
    + (* x<>y *)
      apply IHt.
      rewrite update_permute; auto.
Qed.

(** 上述引理陈述中的一个技术细节是：我们假设 [v] 在【空】语境中
    具有类型 [U]，换句话说，我们假设 [v] 是闭合的。
    （由于我们使用的是简单的、非【捕获避免|Capture Avoiding】
    的替换定义，把非闭合项替换进其他项是没有意义的。
    幸运的是，我们只需要闭合项！）
 *)

(** **** Exercise: 3 stars, advanced (substitution_preserves_typing_from_typing_ind)

    说明 substitution_preserves_typing 也可以通过对定型导出式
    归纳来证明，而非对项归纳。 *)
Lemma substitution_preserves_typing_from_typing_ind : forall Gamma x U t v T,
  <{ x |-> U ; Gamma |-- t \in T }> ->
  <{ empty |-- v \in U }>   ->
  <{ Gamma |-- [x:=v]t \in T }>.
Proof.
  intros Gamma x U t v T Ht Hv.
  remember (x |-> U; Gamma) as Gamma'.
  generalize dependent Gamma.
  induction Ht; intros Gamma' G; simpl; eauto.
 (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 主定理 *)

(** 我们现在具备了证明保型性所需的要素：若闭合且良型的项 [t]
    具有类型 [T] 并走到一步到 [t']，则 [t'] 也是具有类型 [T]
    的闭合项。换句话说，小步归约关系保持类型。 *)

Theorem preservation : forall t t' T,
  <{ empty |-- t \in T }> ->
  t --> t'  ->
  <{ empty |-- t' \in T }>.

(** 【证明】：对 [|-- t \in T] 的导出式归纳。

    - 我们可以立即排除 [T_Var]、[T_Abs]、[T_True] 与 [T_False]
      作为导出式的最后规则。这些情况下 [t] 都不能走一步。

    - 若导出式的最后规则是 [T_App]，则 [t = t1 t2]。
      子导出式表明 [|-- t1 \in T2->T] 与 [|-- t2 \in T2]。
      还有两个归纳假设：(1) [t1 --> t1'] 蕴含 [|-- t1' \in T2->T]，
      且 (2) [t2 --> t2'] 蕴含 [|-- t2' \in T2]。
      现在有三个子情况要考虑，对应可用于表明 [t1 t2] 走一步
      到 [t'] 的每条规则。

        - 若 [t1 t2] 由 [ST_App1] 走一步，[t1] 走到 [t1']，
          则由第一个归纳假设，[t1'] 与 [t1] 具有相同类型
          （[|-- t1' \in T2->T]）。于是由 [T_App]，
          [t1' t2] 具有类型 [T]。

        - [ST_App2] 情况类似，使用第二个归纳假设。

        - 若 [t1 t2] 由 [ST_AppAbs] 走一步，则
          [t1 = \x:T0,t0]，且 [t1 t2] 归约到 [[x0:=t2]t0]；
          所需结果现在由替换引理得出。

    - 若导出式的最后规则是 [T_If]，则
      [t = if t1 then t2 else t3]，其中 [|-- t1 \in Bool]、
      [|-- t2 \in T1] 与 [|-- t3 \in T1]，并有三个归纳假设：
      (1) [t1 --> t1'] 蕴含 [|-- t1' \in Bool]，
      (2) [t2 --> t2'] 蕴含 [|-- t2' \in T1]，
      且 (3) [t3 --> t3'] 蕴含 [|-- t3' \in T1]。

      同样有三个子情况要考虑，取决于 [t] 如何归约。

        - 若 [t] 由 [ST_IfTrue] 或 [ST_IfFalse] 归约到 [t2]
          或 [t3]，结果是直接的，因为 [t2] 与 [t3] 与 [t]
          具有相同类型。

        - 否则，[t] 由 [ST_If] 归约，所需结论直接由第一个
          归纳假设得出。 *)

Proof with eauto.
  intros t t' T HT. generalize dependent t'.
  remember empty as Gamma.
  induction HT;
       intros t' HE; subst;
       try solve [inversion HE; subst; auto].
  - (* T_App *)
    inversion HE; subst...
    (* 多数情况由归纳直接得到，
       [eauto] 会处理它们 *)
    + (* ST_AppAbs *)
      apply substitution_preserves_typing with T2...
      inversion HT1...
Qed.

(** **** Exercise: 2 stars, standard, especially useful (subject_expansion_stlc)

    [Types] 一章中的一个练习曾问及算术与布尔表达式简单语言的
    【主体扩张|Subject Expansion】性质。该性质对那种语言不成立，
    对 STLC 也失败。也就是说，并非总有：若 [t --> t']
    且 [empty |-- t' \in T]，则 [empty |-- t \in T]。
    请通过给出一个【不涉及条件表达式】的反例来表明这一点。 *)

(* FILL IN HERE *)

Theorem not_subject_expansion:
  exists t t' T, t --> t' /\ <{ empty |-- t' \in T }> /\ ~ <{ empty |-- t \in T }>.
Proof.
  (* 注意：写 "exists <{ ... }>" 以使用 STLC 项记法，
     写 exists <{{ ... }}> 以使用 STLC 类型记法。
   *)
  (* FILL IN HERE *) Admitted.

(* Do not modify the following line: *)
Definition manual_grade_for_subject_expansion_stlc : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 类型可靠性 *)

(** **** Exercise: 2 stars, standard, optional (type_soundness)

    把可进性与保型性放在一起，表明良型的项
    【永远不会】到达【卡住|Stuck】状态。 *)

Definition stuck (t:tm) : Prop :=
  (normal_form step) t /\ ~ value t.

Corollary type_soundness : forall t t' T,
  <{ empty |-- t \in T }> ->
  t -->* t' ->
  ~(stuck t').
Proof.
  intros t t' T Hhas_type Hmulti. unfold stuck.
  intros [Hnf Hnot_val]. unfold normal_form in Hnf.
  induction Hmulti.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 类型唯一性 *)

(** **** Exercise: 3 stars, standard (unique_types)

    STLC 的另一个好性质是【类型唯一性|Uniqueness of Types】：
    给定的项（在给定语境下）至多具有一个类型。 *)

Theorem unique_types : forall Gamma e T T',
  <{ Gamma |-- e \in T }> ->
  <{ Gamma |-- e \in T' }> ->
  T = T'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 语境不变性（选读） *)

(** 与有类型语言相关的另一个标准技术引理是
    【语境不变性|Context Invariance】。它表明定型在对语境 [Gamma]
    做「无关紧要的改变」下得以保持，特别是不改变项的任何
    自由变量的改变。在本节中，我们为该系统确立这一性质，
    并在此过程中引入其他一些标准术语。 *)

(** 首先，我们需要定义项中的【自由变量|Free Variables】。
    自由变量出现在项中这样的位置：
    该位置不在绑定同名变量的外层函数抽象作用域内。

    更技术化地：变量 [x] 在项 _t_ 中【自由出现】，
    是指 [t] 含有 [x] 的某次出现，
    且该出现不在标记为 [x] 的抽象之下。
    例如：
      - 在 [\x:T->U, x y] 中 [y] 自由出现，而 [x] 不会；
      - 在 [(\x:T->U, x y) x] 中 [x] 与 [y] 都自由出现；
      - 在 [\x:T->U, \y:T, x y] 中没有变量自由出现。

      形式化地： *)

Inductive appears_free_in (x : string) : tm -> Prop :=
  | afi_var : appears_free_in x <{x}>
  | afi_app1 : forall t1 t2,
      appears_free_in x t1 ->
      appears_free_in x <{t1 t2}>
  | afi_app2 : forall t1 t2,
      appears_free_in x t2 ->
      appears_free_in x <{t1 t2}>
  | afi_abs : forall y T1 t1,
      y <> x  ->
      appears_free_in x t1 ->
      appears_free_in x <{\y:T1, t1}>
  | afi_if1 : forall t1 t2 t3,
      appears_free_in x t1 ->
      appears_free_in x <{if t1 then t2 else t3}>
  | afi_if2 : forall t1 t2 t3,
      appears_free_in x t2 ->
      appears_free_in x <{if t1 then t2 else t3}>
  | afi_if3 : forall t1 t2 t3,
      appears_free_in x t3 ->
      appears_free_in x <{if t1 then t2 else t3}>.

Hint Constructors appears_free_in : core.

(** 项的【自由变量】就是在其中自由出现的变量。
    这给了我们另一种定义【闭合|Closed】项的方式，
    可以说更好的一种，因为它甚至适用于非良型的项。
    事实上，这才是「闭合」一词的标准定义。 *)

Definition closed (t:tm) :=
  forall x, ~ appears_free_in x t.

(** 反过来，【开项|Open Term】是可能含有自由变量的项。
    （也就是说，每个项都是开项；闭项是开项的子集。
    「开」精确地意为「可能含有自由变量」。） *)

(** **** Exercise: 1 star, standard, optional (afi)

    （正式选读，但强烈推荐！）请在下面空白处用非形式化推理规则
    记法写出 [appears_free_in] 关系的规则。（你喜欢什么记法约定
    都可以，本练习的重点只是让你思考一下每条规则的含义。）
    尽管这是一个相当底层、技术性的定义，理解它对理解替换及其
    性质至关重要，而那才是 lambda-演算的真正要害。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_afi : option (nat*string) := None.
(** [] *)

(** 接下来，我们表明：若变量 [x] 在项 [t] 中自由出现，
    且我们知道 [t] 在语境 [Gamma] 中良型，则 [Gamma]
    必为 [x] 赋予了某个类型。 *)

Lemma free_in_context : forall x t T Gamma,
   appears_free_in x t ->
   <{ Gamma |-- t \in T }> ->
   exists T', Gamma x = Some T'.

(** 【证明】：我们对 [x] 在 [t] 中自由出现的证明作归纳，
    表明对所有语境 [Gamma]，若 [t] 在 [Gamma] 下良型，
    则 [Gamma] 为 [x] 赋予某个类型。

    - 若所用的最后规则是 [afi_var]，则 [t = x]，且由 [t]
      在 [Gamma] 下良型的假设，我们立即得到 [Gamma] 为 [x]
      赋予了类型。

    - 若所用的最后规则是 [afi_app1]，则 [t = t1 t2] 且 [x]
      在 [t1] 中自由出现。由于 [t] 在 [Gamma] 下良型，
      由定型规则可知 [t1] 也必然良型，归纳假设随即告诉我们
      [Gamma] 为 [x] 赋予了类型。

    - 其余几乎所有情况都类似：[x] 在 [t] 的某个子项中自由
      出现，且由于 [t] 在 [Gamma] 下良型，我们知道 [x]
      所出现的那个 [t] 的子项也在 [Gamma] 下良型，
      归纳假设恰好给出我们想要的结论。

    - 唯一剩下的是 [afi_abs]。在这种情况下
      [t = \y:T1,t1] 且 [x] 在 [t1] 中自由出现，我们也知道
      [x] 不同于 [y]。与之前情况的不同之处在于：尽管 [t]
      在 [Gamma] 下良型，其主体 [t1] 却在 [y|->T1; Gamma]
      下良型，所以归纳假设使我们能得出扩展语境 [y|->T1; Gamma]
      为 [x] 赋予了某个类型。要得出 [Gamma] 为 [x] 赋予类型，
      我们援引引理 [update_neq]，并注意 [x] 与 [y]
      是不同的变量。 *)

(** **** Exercise: 2 stars, standard (free_in_context)

    完成下面的证明。 *)

Proof.
  intros x t T Gamma H H0. generalize dependent Gamma.
  generalize dependent T.
  induction H as [| | |y T1 t1 H H0 IHappears_free_in| | |];
         intros; try solve [inversion H0; eauto].
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 由 [free_in_context] 引理立即可得：任何在空语境中良型的
    项 [t] 都是闭合的（它没有自由变量）。 *)

(** **** Exercise: 2 stars, standard, optional (typable_empty__closed) *)
Corollary typable_empty__closed : forall t T,
    <{ empty |-- t \in T }> ->
    closed t.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 最后，我们确立【语境不变性|Context Invariance】。当我们有某个
    定型关系 [Gamma |-- t \in T] 的证明、又需要把 [Gamma]
    换成另一个语境 [Gamma'] 时，它很有用。何时可以安全地
    这样做？直观上，至少必须 [Gamma'] 对 [t] 中自由出现的
    所有变量赋予与 [Gamma] 相同的类型。事实上，这正是
    所需的唯一条件。 *)

Lemma context_invariance : forall Gamma Gamma' t T,
     <{ Gamma |-- t \in T }> ->
     (forall x, appears_free_in x t -> Gamma x = Gamma' x) ->
     <{ Gamma' |-- t \in T }>.

(** 【证明】：对 [Gamma |-- t \in T] 的导出式归纳。

    - 若导出式的最后规则是 [T_Var]，则 [t = x] 且
      [Gamma x = T]。由假设 [Gamma' x = T] 也成立，
      于是由 [T_Var] 得 [Gamma' |-- t \in T]。

    - 若最后规则是 [T_Abs]，则 [t = \y:T2, t1]，其中
      [T = T2 -> T1] 且 [y|->T2; Gamma |-- t1 \in T1]。
      归纳假设指出：对任何语境 [Gamma'']，若 [y|->T2; Gamma]
      与 [Gamma''] 对 [t1] 中所有自由变量赋予相同类型，
      则 [t1] 在 [Gamma''] 下具有类型 [T1]。
      设 [Gamma'] 是在 [t] 的自由变量上与 [Gamma] 一致的语境；
      我们必须表明 [Gamma' |-- \y:T2, t1 \in T2 -> T1]。

      由 [T_Abs]，只需表明 [y|->T2; Gamma' |-- t1 \in T1]。
      由归纳假设（取 [Gamma'' = y|->T2;Gamma']），只需表明
      [y|->T2;Gamma] 与 [y|->T2;Gamma'] 对 [t1] 中自由出现的
      所有变量一致。

      [t1] 中自由出现的任何变量必是 [y] 或别的变量。
      [y|->T2; Gamma] 与 [y|->T2; Gamma'] 显然在 [y] 上一致。
      否则，注意 [t1] 中除 [y] 外自由出现的任何变量也在
      [t = \y:T2, t1] 中自由出现，且由假设 [Gamma] 与 [Gamma']
      对所有这样的变量一致；于是 [y|->T2; Gamma] 与
      [y|->T2; Gamma'] 也一致。

    - 若最后规则是 [T_App]，则 [t = t1 t2]，其中
      [Gamma |-- t1 \in T2 -> T] 且 [Gamma |-- t2 \in T2]。
      一个归纳假设指出：对所有语境 [Gamma']，若 [Gamma']
      在 [t1] 的自由变量上与 [Gamma] 一致，则 [t1] 在 [Gamma']
      下具有类型 [T2 -> T]；对 [t2] 有类似归纳假设。
      在假设 [Gamma'] 对 [t1 t2] 的所有自由变量与 [Gamma]
      一致的条件下，我们必须表明 [t1 t2] 在 [Gamma'] 下也
      具有类型 [T]。由 [T_App]，只需表明 [t1] 与 [t2]
      各自在 [Gamma'] 下与在 [Gamma] 下具有相同类型。
      但 [t1] 中所有自由变量也在 [t1 t2] 中自由出现，
      [t2] 亦然；于是所需结果由归纳假设得出。 *)

(** **** Exercise: 3 stars, standard, optional (context_invariance)

    完成下面的证明。 *)
Proof.
  intros.
  generalize dependent Gamma'.
  induction H as [| ? x0 ????? | | | |]; intros; auto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 语境不变性引理实际上可以代替弱化引理，来证明前面陈述的
    关键替换引理。 *)

(* ################################################################# *)
(** * 额外练习 *)

(** **** Exercise: 1 star, standard, optional (progress_preservation_statement)

    （正式选读，但强烈推荐！）不要偷看上面的陈述，
    请写下简单类型 lambda-演算的可进性与保型性定理
    （作为 Rocq 定理）。证明可以写 [Admitted]。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_progress_preservation_statement : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (stlc_variation1)

    假设我们加入一个新项 [zap]，其归约规则如下

                         ---------                  (ST_Zap)
                         t --> zap

以及如下定型规则：

                      -------------------           (T_Zap)
                      Gamma |-- zap \in T

    在这些规则存在时，STLC 的下列哪些性质仍成立？
    对每个性质，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_stlc_variation1 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (stlc_variation2)

    或者，假设我们加入一个新项 [foo]，其归约规则如下：

                       -----------------                (ST_Foo1)
                       (\x:A, x) --> foo

                         ------------                   (ST_Foo2)
                         foo --> true

    在该规则存在时，STLC 的下列哪些性质仍成立？
    对每一条，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_stlc_variation2 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (stlc_variation3)

    或者，假设我们从 [step] 关系中移除规则 [ST_App1]。
    在该规则存在时，STLC 的下列哪些性质仍成立？
    对每一条，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_stlc_variation3 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (stlc_variation4)

    或者，假设我们向归约关系加入如下新规则：

            ----------------------------------        (ST_FunnyIfTrue)
            (if true then t1 else t2) --> true

    在该规则存在时，STLC 的下列哪些性质仍成立？
    对每一条，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 2 stars, standard, optional (stlc_variation5)

    或者，假设我们向定型关系加入如下新规则：

                 Gamma |-- t1 \in Bool->Bool->Bool
                     Gamma |-- t2 \in Bool
                 ---------------------------------       (T_FunnyApp)
                    Gamma |-- t1 t2 \in Bool

    在该规则存在时，STLC 的下列哪些性质仍成立？
    对每一条，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 2 stars, standard, optional (stlc_variation6)

    或者，假设我们向定型关系加入如下新规则：

                    Gamma |-- t1 \in Bool
                    Gamma |-- t2 \in Bool
                    ------------------------            (T_FunnyApp')
                    Gamma |-- t1 t2 \in Bool

    在该规则存在时，STLC 的下列哪些性质仍成立？
    对每一条，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 2 stars, standard, optional (stlc_variation7)

    假设我们向 STLC 的定型关系加入如下新规则：

                         ---------------------- (T_FunnyAbs)
                         |-- \x:Bool,t \in Bool

    在该规则存在时，STLC 的下列哪些性质仍成立？
    对每一条，写「仍成立」或「变为假」。若某性质变为假，
    请给出反例。

      - [step] 的确定性
(* FILL IN HERE *)
      - 可进性
(* FILL IN HERE *)
      - 保型性
(* FILL IN HERE *)
*)
(** [] *)

End STLCProp.

(* ================================================================= *)
(** ** 练习：带算术的 STLC *)

(** 为了解 STLC 如何能作为真实编程语言的核心发挥作用，
    让我们为它添加一个具体的数值基类型、若干常量与
    原始运算符。 *)

Module STLCArith.
Import STLC.

(** 对类型，我们添加自然数基类型（为简洁起见移除布尔值）。 *)

Inductive ty : Type :=
  | Ty_Arrow : ty -> ty -> ty
  | Ty_Nat  : ty.

(** 对项，我们添加自然数常量，以及后继、前驱、乘法与零测试。 *)

Inductive tm : Type :=
  | tm_var : string -> tm
  | tm_app : tm -> tm -> tm
  | tm_abs : string -> ty -> tm -> tm
  | tm_const  : nat -> tm
  | tm_succ : tm -> tm
  | tm_pred : tm -> tm
  | tm_mult : tm -> tm -> tm
  | tm_if0 : tm -> tm -> tm -> tm.

Notation "<{{ x }}>" := x (x custom stlc_ty).

Notation "( t )" := t (in custom stlc_ty at level 0, t custom stlc_ty) : stlc_scope.
Notation "S -> T" := (Ty_Arrow S T) (in custom stlc_ty at level 99, right associativity) : stlc_scope.

Notation "$( t )" := t (in custom stlc_ty at level 0, t constr) : stlc_scope.

Notation "$( x )" := x (in custom stlc_tm at level 0, x constr, only parsing) : stlc_scope.
Notation "x" := x (in custom stlc_tm at level 0, x constr at level 0) : stlc_scope.
Notation "<{ e }>" := e (e custom stlc_tm at level 200) : stlc_scope.
Notation "( x )" := x (in custom stlc_tm at level 0, x custom stlc_tm) : stlc_scope.

Notation "x y" := (tm_app x y) (in custom stlc_tm at level 10, left associativity) : stlc_scope.
Notation "\ x : t , y" :=
  (tm_abs x t y) (in custom stlc_tm at level 200, x global,
                     t custom stlc_ty,
                     y custom stlc_tm at level 200,
                     left associativity).
Coercion tm_var : string >-> tm.
Arguments tm_var _%_string.

Notation "'Nat'" := Ty_Nat (in custom stlc_ty at level 0).
Notation "'succ' x" := (tm_succ x) (in custom stlc_tm at level 10,
                                     x custom stlc_tm at level 0) : stlc_scope.
Notation "'pred' x" := (tm_pred x) (in custom stlc_tm at level 10,
                                     x custom stlc_tm at level 0) : stlc_scope.
Notation "x * y" := (tm_mult x y) (in custom stlc_tm at level 95,
                                      right associativity) : stlc_scope.
Notation "'if0' x 'then' y 'else' z" :=
  (tm_if0 x y z) (in custom stlc_tm at level 0,
                    x custom stlc_tm at level 0,
                    y custom stlc_tm at level 0,
                    z custom stlc_tm at level 0) : stlc_scope.

Coercion tm_const : nat >-> tm.

(** 在这个扩展练习中，你的任务是完成带算术扩展的 STLC 的
    定义与性质的形式化。具体地：

    从与 STLC 相同的规则与项出发，补全 STLCArith 的核心定义。
    然后证明我们提供的关键引理与定理。和以前一样，
    你将需要定义并证明辅助引理。

    还必须补全 "Reserved Notation"、"Notation"
    与 "Hint Constructors"。

    提示：若你得到错误「STLC.tm」而非项 "tm"，则 Rocq
    取用了旧记法（如 subst），而非 STLCArith 的新记法，
    所以你需要先用新记法覆盖旧记法才能使用。

    提交前请确保 Rocq 接受整个文件。 *)

(** **** Exercise: 5 stars, standard (STLCArith.subst) *)
Fixpoint subst (x : string) (s : tm) (t : tm) : tm
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** （填写时你需要去掉本定义末尾的句点并加入

    where "'[' x ':=' s ']' t" := (subst x s t) (in custom stlc_tm).

    ） *)

Inductive value : tm -> Prop :=
  (* FILL IN HERE *)
.

Hint Constructors value : core.

Reserved Notation "t '-->' t'" (at level 40).

Inductive step : tm -> tm -> Prop :=
  (* FILL IN HERE *)
where "t '-->' t'" := (step t t').

Notation multistep := (multi step).
Notation "t1 '-->*' t2" := (multistep t1 t2) (at level 40).

Hint Constructors step : core.

(* 一个示例 *)

Example Nat_step_example : exists t,
<{(\x: Nat, \y: Nat, x * y ) $(3) $(2) }> -->* t.
Proof. (* FILL IN HERE *) Admitted.

(* 定型 *)

Definition context := partial_map ty.

Inductive has_type : context -> tm -> ty -> Prop :=
  (* FILL IN HERE *)
where "<{ Gamma '|--' t '\in' T }>" := (has_type Gamma t T).

Hint Constructors has_type : core.

(* 一个示例 *)

Example Nat_typing_example :
   <{ empty |-- ( \x: Nat, \y: Nat, x * y ) $(3) $(2) \in Nat }>.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 技术定理 *)

(** 下面的引理与之前【完全】一样证明。 *)

(** **** Exercise: 4 stars, standard (STLCArith.weakening) *)
Lemma weakening : forall Gamma Gamma' t T,
     includedin Gamma Gamma' ->
     <{ Gamma  |-- t \in T }> ->
     <{ Gamma' |-- t \in T }>.
Proof. (* FILL IN HERE *) Admitted.

(* FILL IN HERE *)

(** [] *)

(* 保型性 *)
(* 提示：你需要定义并证明与之前相同的辅助引理 *)

(** **** Exercise: 4 stars, standard (STLCArith.preservation) *)
Theorem preservation : forall t t' T,
  <{ empty |-- t \in T }> ->
  t --> t'  ->
  <{ empty |-- t' \in T }>.
Proof with eauto. (* FILL IN HERE *) Admitted.

(** [] *)

(* 可进性 *)

(** **** Exercise: 4 stars, standard (STLCArith.progress) *)
Theorem progress : forall t T,
  <{ empty |-- t \in T }> ->
  value t \/ exists t', t --> t'.
Proof with eauto. (* FILL IN HERE *) Admitted.
(** [] *)

End STLCArith.

(* 2026-11-26 15:07 *)
