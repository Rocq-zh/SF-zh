(** * Types: 类型系统 *)

(** 我们下一个主要话题是【类型系统|Type System】，
     即按照表达式结果的「形状」给表达式分类的静态程序分析。
     我们先从能想象得到的最简单语言的有类型版本开始。
     由此介绍类型与【定型规则|Typing Rule】的基本概念，
     再给出类型系统的两条基本定理：
     【保型性|Preservation】与【可进性|Progress】。
     在 [Stlc] 一章中，我们将转向
     【简单类型 Lambda-演算|Simply Typed Lambda-Calculus】，
     它是每个现代函数式编程语言的核心（包括 Rocq！）。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Arith.
From PLF Require Import Maps.
From PLF Require Import Smallstep.
Set Default Goal Selector "!".

Hint Constructors multi : core.

(* ################################################################# *)
(** * 有类型算术表达式 *)

(** 作为对类型系统讨论的引入，让我们像往常一样从一个微型
     玩具语言开始。我们希望程序有可能因运行时类型错误而出错。
     为此，语言要比 [Smallstep] 一章中的常量与加法语言
     稍微复杂一点。只有一种数据（例如数字）太简单；
     有两种（数字和布尔值）就足以讲出一个有趣的故事。

     语言的定义完全是例行公事。 *)

(* ================================================================= *)
(** ** 语法 *)

(** 非形式化的语法如下：

    t ::= true
        | false
        | if t then t else t
        | 0
        | succ t
        | pred t
        | iszero t
*)
(** 形式化的如下： *)
Module TM.

Inductive tm : Type :=
  | tru : tm
  | fls : tm
  | ite : tm -> tm -> tm -> tm
  | zro : tm
  | scc : tm -> tm
  | prd : tm -> tm
  | iszro : tm -> tm.

Declare Custom Entry tm.
Declare Scope tm_scope.
Notation "'true'"  := true (at level 1): tm_scope.
Notation "'true'" := (tru) (in custom tm at level 0): tm_scope.
Notation "'false'"  := false (at level 1): tm_scope.
Notation "'false'" := (fls) (in custom tm at level 0): tm_scope.
Notation "<{ e }>" := e (e custom tm at level 99): tm_scope.
Notation "( x )" := x (in custom tm, x at level 99): tm_scope.
Notation "x" := x (in custom tm at level 0, x constr at level 0): tm_scope.
Notation "'0'" := (zro) (in custom tm at level 0): tm_scope.
Notation "'0'"  := 0 (at level 1): tm_scope.
Notation "'succ' x" := (scc x) (in custom tm at level 90, x custom tm at level 80): tm_scope.
Notation "'pred' x" := (prd x) (in custom tm at level 90, x custom tm at level 80): tm_scope.
Notation "'iszero' x" := (iszro x) (in custom tm at level 80, x custom tm at level 70): tm_scope.
Notation "'if' c 'then' t 'else' e" := (ite c t e)
                 (in custom tm at level 90, c custom tm at level 80,
                  t custom tm at level 80, e custom tm at level 80): tm_scope.
Local Open Scope tm_scope.

(** 【值|Value】是 [true]、[false] 和数值…… *)
Inductive bvalue : tm -> Prop :=
  | bv_true : bvalue <{ true }>
  | bv_false : bvalue <{ false }>.

Inductive nvalue : tm -> Prop :=
  | nv_0 : nvalue <{ 0 }>
  | nv_succ : forall t, nvalue t -> nvalue <{ succ t }>.

Definition value (t : tm) := bvalue t \/ nvalue t.

Hint Constructors bvalue nvalue : core.
Hint Unfold value : core.

(* ================================================================= *)
(** ** 操作语义 *)

(** 单步关系如下，先非形式化……

                   -------------------------------                   (ST_IfTrue)
                   if true then t1 else t2 --> t1

                   -------------------------------                  (ST_IfFalse)
                   if false then t1 else t2 --> t2

                               t1 --> t1'
            ------------------------------------------------             (ST_If)
            if t1 then t2 else t3 --> if t1' then t2 else t3

                             t1 --> t1'
                         --------------------                          (ST_Succ)
                         succ t1 --> succ t1'

                           ------------                               (ST_Pred0)
                           pred 0 --> 0

                         numeric value v
                        -------------------                        (ST_PredSucc)
                        pred (succ v) --> v

                              t1 --> t1'
                         --------------------                          (ST_Pred)
                         pred t1 --> pred t1'

                          -----------------                         (ST_IsZero0)
                          iszero 0 --> true

                         numeric value v
                      -------------------------                  (ST_IsZeroSucc)
                      iszero (succ v) --> false

                            t1 --> t1'
                       ------------------------                      (ST_IsZero)
                       iszero t1 --> iszero t1'
*)

(** ……然后形式化： *)

Reserved Notation "t '-->' t'" (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_IfTrue : forall t1 t2,
      <{ if true then t1 else t2 }> --> t1
  | ST_IfFalse : forall t1 t2,
      <{ if false then t1 else t2 }> --> t2
  | ST_If : forall c c' t2 t3,
      c --> c' ->
      <{ if c then t2 else t3 }> --> <{ if c' then t2 else t3 }>
  | ST_Succ : forall t1 t1',
      t1 --> t1' ->
      <{ succ t1 }> --> <{ succ t1' }>
  | ST_Pred0 :
      <{ pred 0 }> --> <{ 0 }>
  | ST_PredSucc : forall v,
      nvalue v ->
      <{ pred (succ v) }> --> v
  | ST_Pred : forall t1 t1',
      t1 --> t1' ->
      <{ pred t1 }> --> <{ pred t1' }>
  | ST_IsZero0 :
      <{ iszero 0 }> --> <{ true }>
  | ST_IsZeroSucc : forall v,
       nvalue v ->
      <{ iszero (succ v) }> --> <{ false }>
  | ST_IsZero : forall t1 t1',
      t1 --> t1' ->
      <{ iszero t1 }> --> <{ iszero t1' }>

where "t '-->' t'" := (step t t').

Hint Constructors step : core.

(** [ST_PredSucc] 与 [ST_IszeroSucc] 中的 [nvalue] 条件
     对确定性是必需的（将在下面一个可选练习中证明）。 *)

(** 注意 [step] 关系并不关心被步进的表达式在全局上
     是否有意义。它只检查【下一步】归约中的操作是否作用于
     正确种类的操作数。
     例如，项 [succ true] 无法步进，但这个几乎同样明显无意义的项

       succ (if true then true else true)

     却可以步进（一次，然后卡住）。 *)

(* ================================================================= *)
(** ** 正规形与值 *)

(** 关于这个 [step] 关系，首先要注意：
     [Smallstep] 一章中的强可进性定理在这里失效了。
     存在一些项是【正规形|Normal Form】（它们无法步进），
     却不是值（它们不在我们对可能「归约结果」的定义之中）。

     这样的项是【卡住|Stuck】的。 *)

Notation step_normal_form := (normal_form step).

Definition stuck (t : tm) : Prop :=
  step_normal_form t /\ ~ value t.

Hint Unfold stuck : core.

(** **** Exercise: 2 stars, standard (some_term_is_stuck) *)
Example some_term_is_stuck :
  exists t, stuck t.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 然而，尽管值与正规形在这个语言中【并不】相同，
     值的集合是正规形集合的子集。

     这一点很重要，因为它表明我们没有不小心把某些值
     定义成还能继续步进的样子。 *)

(** **** Exercise: 3 stars, standard (value_is_nf) *)
Lemma value_is_nf : forall t,
  value t -> step_normal_form t.
Proof.
  (* FILL IN HERE *) Admitted.

(** （提示：在这个证明中你会遇到一处需要使用归纳来推理
     一个已知是数值的项。归纳既可以对项本身进行，
     也可以对它是数值这一证据进行。两种方式都能完成证明，
     但你会发现其中一种要短得多。作为练习，
     请试着用两种方式各完成一遍证明。）

    [] *)

(** **** Exercise: 3 stars, standard, optional (step_deterministic)

    使用 [value_is_nf] 来表明 [step] 关系也是确定的。 *)

Theorem step_deterministic:
  deterministic step.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 定型 *)

(** 下一个关键观察是：这个语言虽有卡住的项，
     它们却总是无意义的。它们以一种我们甚至【不希望】其有意义的
     方式混合了布尔值和数字。我们可以定义一个
     【定型关系|Typing Relation】来轻易排除这些
     【非良型|Ill-Formed】的项。该关系把项与它们最终结果的类型
     （数值或布尔值）联系起来。 *)

Inductive ty : Type :=
  | Bool : ty
  | Nat : ty.

(** 在非形式化记号中，定型关系常写作 [|-- t \in T]，
     读作「[t] 有类型 [T]」。[|--] 符号叫做【十字转门|Turnstile】。
     下面我们将看到更丰富的定型关系。其中十字转门左侧
     会写出一个或多个「语境」参数。目前，语境总是空的。

                           -----------------                   (T_True)
                           |-- true \in Bool

                          ------------------                   (T_False)
                          |-- false \in Bool

           |-- t1 \in Bool    |-- t2 \in T    |-- t3 \in T
           -----------------------------------------------     (T_If)
                   |-- if t1 then t2 else t3 \in T

                             --------------                    (T_0)
                             |-- 0 \in Nat

                            |-- t1 \in Nat
                          -------------------                  (T_Succ)
                          |-- succ t1 \in Nat

                            |-- t1 \in Nat
                          -------------------                  (T_Pred)
                          |-- pred t1 \in Nat

                            |-- t1 \in Nat
                          ----------------------               (T_IsZero)
                          |-- iszero t1 \in Bool
*)

Declare Custom Entry ty.
Notation "'Nat'" := Nat (in custom ty).
Notation "'Bool'" := Bool (in custom ty).
Notation "x" := x (in custom ty, x global).

Reserved Notation "<{ '|--' t '\in' T }>"
            (at level 0, t custom tm, T custom ty).

Inductive has_type : tm -> ty -> Prop :=
  | T_True :
       <{ |-- true \in Bool }>
  | T_False :
       <{ |-- false \in Bool }>
  | T_If : forall t1 t2 t3 T,
       <{ |-- t1 \in Bool }> ->
       <{ |-- t2 \in T }> ->
       <{ |-- t3 \in T }> ->
       <{ |-- if t1 then t2 else t3 \in T }>
  | T_0 :
       <{ |-- 0 \in Nat }>
  | T_Succ : forall t1,
       <{ |-- t1 \in Nat }> ->
       <{ |-- succ t1 \in Nat }>
  | T_Pred : forall t1,
       <{ |-- t1 \in Nat }> ->
       <{ |-- pred t1 \in Nat }>
  | T_Iszero : forall t1,
       <{ |-- t1 \in Nat }> ->
       <{ |-- iszero t1 \in Bool }>

where "<{ '|--' t '\in' T }>" := (has_type t T).

Hint Constructors has_type : core.

Example has_type_1 :
  <{ |-- if false then 0 else (succ 0) \in Nat }>.
Proof.
  apply T_If.
  - apply T_False.
  - apply T_0.
  - apply T_Succ. apply T_0.
Qed.

(** （我们已把定型关系的所有构造子加入提示数据库。
     因此 [auto] 策略实际上可以自动找到这个证明。） *)

(** 定型关系是一个【保守】（或【静态】）的近似。
     它不考虑项被归约时会发生什么。特别地，
     它并不计算项的正规形的类型。 *)

Example not_has_type :
  ~ <{ |-- if false then 0 else true \in Bool }>.
Proof.
  intros Contra. solve_by_inverts 2.  Qed.

Example not_has_type' :
  ~ <{ |-- if iszero (succ 0) then succ false else true \in Bool }>.
Proof.
  intros Contra. solve_by_inverts 2.  Qed.

(** **** Exercise: 1 star, standard, optional (succ_hastype_nat__hastype_nat) *)
Example succ_hastype_nat__hastype_nat : forall t,
  <{ |--  succ t \in Nat }> ->
  <{ |-- t \in Nat }>.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 典范形式 *)

(** 下面的两个引理刻画了一个基本事实：
     布尔值与数值的定义和定型关系是一致的。 *)

Lemma bool_canonical : forall t,
  <{ |-- t \in Bool }> -> value t -> bvalue t.
Proof.
  intros t HT [Hb | Hn].
  - assumption.
  - destruct Hn as [ | Hs].
    + inversion HT.
    + inversion HT.
Qed.

Lemma nat_canonical : forall t,
  <{ |-- t \in Nat }> -> value t -> nvalue t.
Proof.
  intros t HT [Hb | Hn].
  - inversion Hb; subst; inversion HT.
  - assumption.
Qed.

(* ================================================================= *)
(** ** 可进性 *)

(** 定型关系具有两个关键性质。

     第一个是良型的正规形不会卡住。反过来说，
     一个良型的项要么是一个值，要么至少可以步进一次。
     我们称之为【可进性|Progress】。 *)

(** **** Exercise: 3 stars, standard (finish_progress) *)
Theorem progress : forall t T,
  <{ |-- t \in T }> ->
  value t \/ exists t', t --> t'.

(** 完成 [progress] 性质的形式化证明。
     （开始前，请先理解下面练习给出的非形式化证明的各部分。
     这会为你节省大量时间。） *)
Proof.
  intros t T HT.
  induction HT; auto.
  (* 像 T_True 和 T_False 这样显然为值的情形
     会被 auto 立即消去 *)
  - (* T_If *)
    right. destruct IHHT1.
    + (* t1 是值 *)
    apply (bool_canonical t1 HT1) in H.
    destruct H.
      * exists t2. auto.
      * exists t3. auto.
    + (* t1 可以步进 *)
      destruct H as [t1' H1].
      exists <{ if t1' then t2 else t3 }>. auto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced, optional (finish_progress_informal)

    完成相应的非形式化证明： *)

(** 【定理】：若 [|-- t \in T]，则 [t] 要么是值，
     要么对某个 [t'] 有 [t --> t']。 *)

(** 【证明】：对 [|-- t \in T] 的导出式作归纳。

    - 若导出式的最后一条规则是 [T_If]，则 [t = if t1
      then t2 else t3]，其中 [|-- t1 \in Bool]、[|-- t2 \in T]
      且 [|-- t3 \in T]。根据归纳假设，[t1] 要么是值，
      要么可以步进到某个 [t1']。

      - 若 [t1] 是值，则由典范形式引理以及 [|-- t1 \in Bool]
        的事实可知 [t1] 是 [bvalue]；也即它要么是 [true]
        要么是 [false]。若 [t1 = true]，则 [t] 由 [ST_IfTrue]
        步进到 [t2]；若 [t1 = false]，则 [t] 由 [ST_IfFalse]
        步进到 [t3]。无论哪种情况 [t] 都能步进，
        这正是我们要证明的。

      - 若 [t1] 自己可以步进，则由 [ST_If]，[t] 也可以。

    - (* FILL IN HERE *)
 *)
(* Do not modify the following line: *)
Definition manual_grade_for_finish_progress_informal : option (nat*string) := None.
(** [] *)

(** 这个定理比我们在 [Smallstep] 一章中看到的
     强可进性定理更有趣，后者中【所有】正规形都是值。
     这里项可以卡住，但仅当它是非良型的时候。 *)

(* ================================================================= *)
(** ** 保型性 *)

(** 定型的第二个性质是：当一个良型项步进时，
     结果仍是一个（同一类型的）良型项。 *)

(** **** Exercise: 2 stars, standard (finish_preservation) *)
Theorem preservation : forall t t' T,
  <{ |-- t \in T }> ->
  t --> t' ->
  <{ |-- t' \in T }>.

(** 完成 [preservation] 性质的形式化证明。
     （同样，请先确保你理解了下面练习中的非形式化证明片段。） *)

Proof.
  intros t t' T HT HE.
  generalize dependent t'.
  induction HT;
    (* 每种情形都需要引入一些东西…… *)
       intros t' HE;
    (* 而且我们可以一次处理若干不可能的情形…… *)
       try solve_by_invert.
    - (* T_If *) inversion HE; subst; clear HE.
      + (* ST_IFTrue *) assumption.
      + (* ST_IfFalse *) assumption.
      + (* ST_If *) apply T_If; try assumption.
        apply IHHT1; assumption.
    (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced, optional (finish_preservation_informal)

    完成下面的非形式化证明： *)

(** 【定理】：若 [|-- t \in T] 且 [t --> t']，则 [|-- t' \in T]。 *)

(** 【证明】：对 [|-- t \in T] 的导出式作归纳。

    - 若导出式的最后一条规则是 [T_If]，则 [t = if t1
      then t2 else t3]，其中 [|-- t1 \in Bool]、[|-- t2 \in T]
      且 [|-- t3 \in T]。

      检查小步归约关系的规则并记住 [t] 形如 [if ...]，
      我们看到可能被用来证明 [t --> t'] 的规则只有
      [ST_IfTrue]、[ST_IfFalse] 或 [ST_If]。

      - 若最后的规则是 [ST_IfTrue]，则 [t' = t2]。
        但我们知道 [|-- t2 \in T]，故证毕。

      - 若最后的规则是 [ST_IfFalse]，则 [t' = t3]。
        但我们知道 [|-- t3 \in T]，故证毕。

      - 若最后的规则是 [ST_If]，则 [t' = if t1' then t2
        else t3]，其中 [t1 --> t1']。我们知道 [|-- t1 \in Bool]，
        所以由归纳假设 [|-- t1' \in Bool]。于是 [T_If] 规则
        给出 [|-- if t1' then t2 else t3 \in T]，这正是所需。

    - (* FILL IN HERE *)
*)
(* Do not modify the following line: *)
Definition manual_grade_for_finish_preservation_informal : option (nat*string) := None.
(** [] *)

(** **** Exercise: 3 stars, standard (preservation_alternate_proof)

    现在改对【求值】导出式（而非定型导出式）作归纳，
     重新证明同一性质。先仔细阅读并思考上面证明的
     开头几行，确保你理解它们在做什么。
     本证明的 setup 类似，但不完全相同。 *)

Theorem preservation' : forall t t' T,
  <{ |-- t \in T }> ->
  t --> t' ->
  <{ |-- t' \in T }>.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 保型性定理常被称作【主语归约|Subject Reduction】。
     它告诉我们，当定型关系的「主语」被归约时会发生什么。
     这一术语来自把定型陈述看作句子的想法，
     其中项是主语，类型是谓语。 *)

(* ================================================================= *)
(** ** 类型可靠性 *)

(** 把可进性与保型性放在一起，我们看到一个良型项
     永远不会到达卡住的状态。 *)

Definition multistep := (multi step).
Notation "t1 '-->*' t2" := (multistep t1 t2) (at level 40).

Corollary soundness : forall t t' T,
  <{ |-- t \in T }> ->
  t -->* t' ->
  ~(stuck t').
Proof.
  intros t t' T HT P. induction P; intros [R S].
  - apply progress in HT. destruct HT; auto.
  - apply IHP.
    + apply preservation with (t := x); auto.
    + unfold stuck. split; auto.
Qed.

(* ================================================================= *)
(** ** 额外练习 *)

(** **** Exercise: 3 stars, standard, especially useful (subject_expansion)

    在看到主语归约性质之后，人们可能会好奇相反的性质
     即主语【扩张】是否也成立。也就是说，是否总有：
     若 [t --> t'] 且 [|-- t' \in T]，则 [|-- t \in T]？
     若是，请证明它。若否，请给出一个反例。

    (* FILL IN HERE *)
*)

Theorem subject_expansion:
  (forall t t' T, t --> t' /\ <{ |-- t' \in T }> -> <{ |-- t \in T }>)
  \/
  ~ (forall t t' T, t --> t' /\ <{ |-- t' \in T }> -> <{ |-- t \in T }>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (variation1)

    假设我们向定型关系添加这条新规则：

      | T_SuccBool : forall t,
           <{ |-- t \in Bool }> ->
           <{ |--  succ t \in Bool }>

   在这条规则存在时，下列哪些性质仍然成立？
   对每个性质写下「仍然成立」或「变为假」。
   若某性质变为假，请给出一个反例。
      - [step] 的确定性
            (* FILL IN HERE *)
      - 可进性
            (* FILL IN HERE *)
      - 保型性
            (* FILL IN HERE *)
*)
(* Do not modify the following line: *)
Definition manual_grade_for_variation1 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (variation2)

    或者，假设我们向 [step] 关系添加这条新规则：

      | ST_Funny1 : forall t2 t3,
           (<{ if true then t2 else t3 }>) --> t3

   在这条规则存在时，上述哪些性质变为假？
   对每个变为假的性质，给出一个反例。
            (* FILL IN HERE *)
*)
(* Do not modify the following line: *)
Definition manual_grade_for_variation2 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (variation3)

    假设我们改为添加这条规则：

      | ST_Funny2 : forall t1 t2 t2' t3,
           t2 --> t2' ->
           (<{ if t1 then t2 else t3 }>) --> (<{ if t1 then t2' else t3 }>)

   在这条规则存在时，上述哪些性质变为假？
   对每个变为假的性质，给出一个反例。
            (* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 2 stars, standard, optional (variation4)

    假设我们改为添加这条规则：

      | ST_Funny3 :
          (<{pred false}>) --> (<{ pred (pred false)}>)

   在这条规则存在时，上述哪些性质变为假？
   对每个变为假的性质，给出一个反例。
(* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 2 stars, standard, optional (variation5)

    假设我们改为添加这条规则：

      | T_Funny4 :
            |-- <{ 0 }> \in Bool

   在这条规则存在时，上述哪些性质变为假？
   对每个变为假的性质，给出一个反例。
(* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 2 stars, standard, optional (variation6)

    假设我们改为添加这条规则：

      | T_Funny5 :
            |--  pred 0 }> \in Bool

   在这条规则存在时，上述哪些性质变为假？
   对每个变为假的性质，给出一个反例。
(* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 3 stars, standard, optional (more_variations)

    仿照上面的练习，自己编几道。
    试着有选择地破坏某些性质：改变定义，
    恰好只破坏其中一个性质，而让其余性质保持不变。
*)
(* FILL IN HERE

    [] *)

(** **** Exercise: 1 star, standard (remove_pred0)

    归约规则 [ST_Pred0] 有点反直觉。
    我们可能觉得，让 [0] 的前驱是未定义的会更合理，
    而非把它定义为 [0]。
    我们能否仅仅从 [step] 的定义中
    移除这条规则来做到这一点？
    这样做会在别处引起问题吗？

(* FILL IN HERE *)
*)
(* Do not modify the following line: *)
Definition manual_grade_for_remove_pred0  : option (nat*string) := None.
(** [] *)

(** **** Exercise: 4 stars, advanced (prog_pres_bigstep)

    假设我们的求值关系是以大步风格定义的。
    请陈述可进性与保型性性质的适当类比。
    （你不需要证明它们。）

    你能看出你的两个性质有什么局限吗？
    它们允许非停机的程序吗？
    为什么我们可能更倾向于用小步语义来陈述保型性与可进性？

(* FILL IN HERE *)
*)
(* Do not modify the following line: *)
Definition manual_grade_for_prog_pres_bigstep : option (nat*string) := None.
(** [] *)
End TM.

(* 2026-11-26 15:07 *)
