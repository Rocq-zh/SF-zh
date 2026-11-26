(** * Smallstep: 小步操作语义 *)

Set Warnings "-notation-overridden".
From Stdlib Require Import Arith.
From Stdlib Require Import EqNat.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
From PLF Require Import Maps.
From PLF Require Import Imp.

Definition FILL_IN_HERE := <{True}>.

(** 到目前为止，我们见过的求值器（针对 [aexp]、[bexp]、命令等）
    都是以「大步」风格写成的。它们指明：给定表达式如何一步求值到
    最终值；或一个命令连同存储如何一步求值到最终存储。

    这种风格对许多目的而言简单而自然。普及它的 Gilles Kahn
    称之为【自然语义|Natural Semantics】。但它也有不擅长之处。
    特别是，它不便谈论【并发|Concurrent】编程语言。
    在这类语言里，程序语义（即行为的本质）不仅包括哪些输入状态
    被映射到哪些输出状态，还包括途中经过的中间状态。
    这一点很关键：并发执行的代码也可能观察到这些中间状态。

    大步风格的另一个缺点更偏技术性，但在许多情况下同样关键。

    假设我们想定义 Imp 的一个变体，其中变量可以存【数】或【数的列表】。
    在这个扩展语言的语法中，可以写下 [2 + nil] 这样奇怪的表达式。
    于是，算术表达式的语义就必须说明这类表达式如何行为。
    一种做法是维持「每个算术表达式都求值到某个数」的约定。
    办法是选择某种把列表看作数的方式，例如规定列表出现在期望数的
    语境中时被解释为 [0]。但这有点像权宜之计。

    自然得多的做法是直接说表达式 [2+nil] 的行为是【未定义|Undefined】的，
    即它根本不求值到任何结果。我们可以轻易做到这一点：
    把 [aeval] 与 [beval] 写成 [Inductive] 命题而非 [Fixpoint]，
    从而让它们成为偏函数而非全函数。

    然而，现在我们遇到一个严重缺陷。在这种语言中，一个命令可能因
    【两个相当不同的原因】，无法把给定起始状态映射到任何结束状态。
    要么执行陷入无限循环；要么程序在某处试图做无意义的操作
    （例如把一个数加到一个列表上），以至于任何求值规则都无法应用。

    这两种结果（不停机与卡在错误配置上）不应混淆。
    我们想要【允许】第一种。允许无限循环，是为获得 [while] 这类通用
    循环构造的便利所付出的代价。我们也要【阻止】第二种，因为它就是
    错误。例如，可以给语言加上某种形式的【类型检查|Typechecking】。
    实际上，这将是本课程余下部分的一个主要主题。
    作为第一步，我们需要一种呈现语义的方式，使我们能够区分
    不停机与错误的「卡住状态」。

    因此，出于种种理由，我们希望有一种更细粒度的方式来定义和推理
    程序行为。这就是本章的主题。我们的目标是用「小步」关系取代
    「大步」的 [eval] 关系。前者对给定程序指明：其计算的原子步骤
    如何执行。 *)

(* ################################################################# *)
(** * 一个玩具语言 *)

(** 为了节省讨论篇幅，我们从一个只包含常量与加法的极简语言开始。
    （为简洁起见，我们用单个字母 [C] 和 [P]（代表 Constant 与 Plus）
    作构造子名。）本章末尾我们会看到如何把这些技术应用到完整的
    Imp 语言上。 *)

Inductive tm : Type :=
  | C : nat -> tm         (* 常量 *)
  | P : tm -> tm -> tm.   (* 加法 *)

(** 这是该语言的一个标准求值器，以到目前为止我们一直在用的
    大步风格写成。 *)

Fixpoint evalF (t : tm) : nat :=
  match t with
  | C n => n
  | P t1 t2 => evalF t1 + evalF t2
  end.

(** 这是同一个求值器，以完全相同的风格写成，但表述为
    一个归纳定义的关系。我们用记号 [t ==> n] 表示「[t] 求值到 [n]」。

                               ---------                               (E_C)
                               C n ==> n

                               t1 ==> n1
                               t2 ==> n2
                           -------------------                         (E_P)
                           P t1 t2 ==> n1 + n2
*)

Reserved Notation " t '==>' n " (at level 50, left associativity).

Inductive eval : tm -> nat -> Prop :=
  | E_C : forall n,
      C n ==> n
  | E_P : forall t1 t2 n1 n2,
      t1 ==> n1 ->
      t2 ==> n2 ->
      P t1 t2 ==> (n1 + n2)

where " t '==>' n " := (eval t n).

Module SimpleArith1.

(** 现在来看与之对应的【小步】求值关系。

                     -------------------------------                (ST_PCC)
                     P (C n1) (C n2) --> C (n1 + n2)

                              t1 --> t1'
                         --------------------                        (ST_P1)
                         P t1 t2 --> P t1' t2

                              t2 --> t2'
                      ----------------------------                   (ST_P2)
                      P (C n1) t2 --> P (C n1) t2'
*)

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_PCC : forall n1 n2,
      P (C n1) (C n2) --> C (n1 + n2)
  | ST_P1 : forall t1 t1' t2,
      t1 --> t1' ->
      P t1 t2 --> P t1' t2
  | ST_P2 : forall n1 t2 t2',
      t2 --> t2' ->
      P (C n1) t2 --> P (C n1) t2'

  where " t '-->' t' " := (step t t').

(** 值得注意的几点：

    - 我们定义的是单个归约步，其中只有一个 [P] 节点被替换为它的值。

    - 每一步找到【最左边】的已就绪 [P] 节点（其两个运算对象都是常量）
      并就地改写它。第一条规则说明如何改写这个 [P] 节点本身；
      另外两条规则说明如何找到它。

    - 只是常量的项无法步进。 *)

(** 让我们暂停一下，看几个用 [step] 关系推理的示例…… *)

(** 如果 [t1] 能步进到 [t1']，那么 [P t1 t2] 就步进到 [P t1' t2]： *)

Example test_step_1 :
      P
        (P (C 1) (C 3))
        (P (C 2) (C 4))
      -->
      P
        (C 4)
        (P (C 2) (C 4)).
Proof.
  apply ST_P1. apply ST_PCC.  Qed.

(** **** Exercise: 1 star, standard (test_step_2)

    只有当左侧完成后，求和的右侧才能步进：如果 [t2] 能步进到 [t2']，
    那么 [P (C n) t2] 就步进到 [P (C n) t2']： *)

Example test_step_2 :
      P
        (C 0)
        (P
          (C 2)
          (P (C 1) (C 3)))
      -->
      P
        (C 0)
        (P
          (C 2)
          (C 4)).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

End SimpleArith1.

(* ################################################################# *)
(** * 关系 *)

(** 我们将使用几个不同的单步关系，因此稍作泛化、给出一些关于
    关系的一般定义与定理会很有帮助。（【《逻辑基础》】的可选章节
    [Rel.v] 更详细地展开了其中一些想法；如果这里的处理显得过于简略，
    回顾那一章可能有用。） *)

(** 集合 [X] 上的【二元关系|Binary Relation】是以 [X] 的两个元素为
    参数的一族命题，即关于 [X] 中元素对的命题。 *)

Definition relation (X : Type) := X -> X -> Prop.

(** 本章这类关系的主要示例是单步归约关系 [-->]，
    以及下方定义的多步变体 [-->*]。还有许多其他示例：
    数上的「等于」「小于」「小于等于」和「是……的平方」关系，
    以及列表和字符串上的「前缀」关系。 *)

(** [-->] 关系的一个简单性质是，与 Imp 的大步求值关系一样，
    它是【确定|Deterministic】。

    【定理】：对每个 [t]，至多存在一个 [t'] 使得 [t] 步进到 [t']
    （[t --> t'] 可证）。 *)

(** 【证明草稿】：我们对 [step x y1] 的一个导出式归纳，
    证明若 [x] 同时步进到 [y1] 和 [y2]，则 [y1] 与 [y2] 相等。
    有几种情况要考虑，取决于该导出式最后使用的规则与给定的
    [step x y2] 导出式最后的规则。

      - 若两者都是 [ST_PCC]，结果立即成立。

      - 两个导出式都以 [ST_P1] 或 [ST_P2] 结尾的情况由归纳假设得出。

      - 不可能出现一个是 [ST_PCC] 而另一个是 [ST_P1] 或 [ST_P2]，
        因为这意味着 [x] 形如 [P t1 t2]，其中 [t1] 与 [t2] 都是常量
        （由 [ST_PCC]），【而且】 [t1] 或 [t2] 之一形如 [P _]。

      - 类似地，不可能一个是 [ST_P1] 而另一个是 [ST_P2]，
        因为这意味着 [x] 形如 [P t1 t2]，其中 [t1] 既形如
        [P t11 t12] 又形如 [C n]。[] *)

(** 形式化地： *)

Definition deterministic {X : Type} (R : relation X) :=
  forall x y1 y2 : X, R x y1 -> R x y2 -> y1 = y2.

Module SimpleArith2.
Import SimpleArith1.

Theorem step_deterministic:
  deterministic step.
Proof.
  unfold deterministic. intros x y1 y2 Hy1.
  generalize dependent y2.
  induction Hy1; intros y2 Hy2.
  - (* ST_PCC *) inversion Hy2; subst.
    + (* ST_PCC *) reflexivity.
    + (* ST_P1 *) inversion H2.
    + (* ST_P2 *) inversion H2.
  - (* ST_P1 *) inversion Hy2; subst.
    + (* ST_PCC *)
      inversion Hy1.
    + (* ST_P1 *)
      apply IHHy1 in H2. rewrite H2. reflexivity.
    + (* ST_P2 *)
      inversion Hy1.
  - (* ST_P2 *) inversion Hy2; subst.
    + (* ST_PCC *)
      inversion Hy1.
    + (* ST_P1 *) inversion H2.
    + (* ST_P2 *)
      apply IHHy1 in H2. rewrite H2. reflexivity.
Qed.

End SimpleArith2.

(** 这个证明中有一些恼人的重复。每次使用 [inversion Hy2]
    都会产生三个子情况，其中只有一个相关（与对 [Hy1] 归纳时
    当前情况相匹配的那个）。另外两个子情况需要通过在假设中
    找出矛盾并对之做反演来排除。

    下面这个名为 [solve_by_inverts] 的自定义策略在此类情况下
    会很有帮助。如果目标能通过对某个假设做反演来解决，它就解决之；
    否则失败。 *)

Ltac solve_by_inverts n :=
  match goal with | H : ?T |- _ =>
  match type of T with Prop =>
    solve [
      inversion H;
      match n with S (S (?n')) => subst; solve_by_inverts (S n') end ]
  end end.

(** 其工作细节并不重要，但它展示了 Rocq 的 [Ltac] 语言
    在以程序方式定义专用策略方面的威力。
    它在当前证明状态中寻找一个类型为 [Prop] 的假设 [H]
    （第二个 [match] 匹配 [Prop]，第一个 [match] 匹配 [H]），
    使得对 [H] 做反演能完全解决当前目标。
    若 [n] 大于 1，随后递归调用同一策略。
    若不存在这样的假设，它就失败。

    我们通常想以参数 [1] 调用 [solve_by_inverts]。
    更大的参数可能导致极慢的证明检查。
    因此我们把 [solve_by_invert] 定义为此情况的简写。 *)

Ltac solve_by_invert :=
  solve_by_inverts 1.

(** 前一定理的证明现在可以简化…… *)

Module SimpleArith3.
Import SimpleArith1.

Theorem step_deterministic_alt: deterministic step.
Proof.
  intros x y1 y2 Hy1.
  generalize dependent y2.
  induction Hy1; intros y2 Hy2;
    inversion Hy2; subst; try solve_by_invert.
  - (* ST_PCC *) reflexivity.
  - (* ST_P1 *)
    apply IHHy1 in H2. rewrite H2. reflexivity.
  - (* ST_P2 *)
    apply IHHy1 in H2. rewrite H2. reflexivity.
Qed.

End SimpleArith3.

(* ================================================================= *)
(** ** 值 *)

(** 接下来，用「值」来重新表述单步归约会很有用。 *)

(** 把 [-->] 关系看作定义了一台【抽象机|Abstract Machine】会很有用：

      - 任意时刻，机器的【状态】是一个项。

      - 机器的【一步】是一个原子计算单位，这里就是一次「加法」运算。

      - 机器的【停机状态】是没有更多计算可做的状态。 *)

(** 于是我们可以如下【执行】项 [t]：

      - 取 [t] 为机器的起始状态。

      - 反复使用 [-->] 关系找出从 [t] 开始、每个状态步进到下一个
        的机器状态序列。

      - 当不再能归约时，把机器的最终状态「读出」作为执行结果。 *)

(** 直观上很清楚，我们机器的最终状态总是形如 [C n]（对某个 [n]）
    的项。我们称这样的项为【值|Value】。 *)

Inductive value : tm -> Prop :=
  | v_C : forall n, value (C n).

(** 引入了值的概念后，我们可以在 [-->] 关系的定义中用它，
    把 [ST_P2] 规则写得稍更优雅一些： *)

(**
                     -------------------------------                (ST_PCC)
                     P (C n1) (C n2) --> C (n1 + n2)

                              t1 --> t1'
                         --------------------                        (ST_P1)
                         P t1 t2 --> P t1' t2

                               value v1
                              t2 --> t2'
                         --------------------                        (ST_P2)
                         P v1 t2 --> P v1 t2'
*)

(** 同样，非形式化表述中的变量名带有重要信息：按约定，
    [v1] 只取遍值，而 [t1] 和 [t2] 取遍任意项。

    （有了这一约定，显式的 [value] 命题可以说是多余的。
    命名约定告诉我们在把非形式化规则翻译到 Rocq 时，该在哪里
    加上它。目前我们保留它，以维持非形式化版本与 Rocq 版本
    规则之间的紧密对应；但以后为了简洁，我们会把它从非形式化
    规则中去掉。） *)

(**  形式化的规则如下： *)

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_PCC : forall n1 n2,
          P (C n1) (C n2)
      --> C (n1 + n2)
  | ST_P1 : forall t1 t1' t2,
        t1 --> t1' ->
        P t1 t2 --> P t1' t2
  | ST_P2 : forall v1 t2 t2',
        value v1 ->                     (* <--- n.b. *)
        t2 --> t2' ->
        P v1 t2 --> P v1 t2'

  where " t '-->' t' " := (step t t').

(** **** Exercise: 3 stars, standard, especially useful (redo_determinism)

    作为对这一改动的健全性检查，让我们重新验证确定性。
    这里给出一个非形式化证明：

    【证明草稿】：我们必须证明，若 [x] 同时步进到 [y1] 和 [y2]，
    则 [y1] 与 [y2] 相等。考虑 [step x y1] 与 [step x y2]
    两个导出式中最后使用的规则。

    - 若两者都是 [ST_PCC]，结果立即成立。

    - 两个导出式都以 [ST_P1] 或 [ST_P2] 结尾的情况由归纳假设得出。

    - 不可能出现一个是 [ST_PCC] 而另一个是 [ST_P1] 或 [ST_P2]，
      因为这意味着 [x] 形如 [P t1 t2]，其中 [t1] 与 [t2] 都是常量
      （由 [ST_PCC]），【而且】 [t1] 或 [t2] 之一形如 [P _]。

    - 类似地，不可能一个是 [ST_P1] 而另一个是 [ST_P2]，
      因为这意味着 [x] 形如 [P t1 t2]，其中 [t1] 既形如
      [P t11 t12] 又是一个值（因而形如 [C n]）。[] *)

(** 这个证明的大部分与上面相同。但为了从练习中获得最大收益，
    你应该试着从头写下自己的形式化版本。只在卡住时才借助先前的
    版本。 *)

Theorem step_deterministic :
  deterministic step.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 强可进性与正规式 *)

(** 我们玩具语言的单步归约定义相当简单。但对更大的语言，
    很容易漏掉某条规则，从而不小心造成某些项：尚未完全归约到值，
    却无法再步进。下面的定理表明我们实际上没有犯这样的错误。 *)

(** 【定理】（【强可进性|Strong Progress】）：若 [t] 是一个项，
    则要么 [t] 是值，要么存在项 [t'] 使得 [t --> t']。 *)

(** 【证明】：对 [t] 归纳。

    - 设 [t = C n]，则 [t] 是值。

    - 设 [t = P t1 t2]，其中（由归纳假设）[t1] 要么是值、
      要么能步进到某个 [t1']，而 [t2] 要么是值、要么能步进到
      某个 [t2']。我们必须证明 [P t1 t2] 要么是值，要么步进到
      某个 [t']。

      - 若 [t1] 与 [t2] 都是值，则由 [ST_PCC]，[t] 能步进。

      - 若 [t1] 是值而 [t2] 能步进，则由 [ST_P2]，[t] 也能。

      - 若 [t1] 能步进，则由 [ST_P1]，[t] 也能。[]

   形式化地： *)

Theorem strong_progress : forall t,
  value t \/ (exists t', t --> t').
Proof.
  induction t.
  - (* C case *) left. apply v_C.
  - (* P case *) right. destruct IHt1 as [IHt1 | [t1' Ht1] ].
    + (* t1 is a value *) destruct IHt2 as [IHt2 | [t2' Ht2] ].
      * (* t2 is a value *) inversion IHt1. inversion IHt2.
        exists (C (n + n0)).
        apply ST_PCC.
      * (* t2 steps *)
        exists (P t1 t2').
        apply ST_P2; auto.
    + (* t1 steps *)
      exists (P t1' t2).
      apply ST_P1. apply Ht1.
Qed.

(** 这一重要性质称为【强可进性】。
    每个项要么是值，要么能步进到某个其他项，从而「取得进展」。
    （限定词「强」把它与后面各章将见到的更精细版本区分开来。
    后者就叫【可进性|Progress】。） *)

(** 「取得进展」这一想法可以扩展。
    它能告诉我们关于该语言中值的一些有趣事实：
    这些值恰好就是在此意义上【不】取得进展的项。

    为了形式化地陈述这一观察，我们先给「无法取得进展的项」起个
    名字，称之为【正规式|Normal Form】。 *)

Definition normal_form {X : Type}
              (R : relation X) (t : X) : Prop :=
  ~ exists t', R t t'.

(** 注意，这一定义指定了对任意集合 [X] 上【任意】关系 [R]，
    何为正规式。它并不只针对我们此刻关心的那个特定的单步归约
    关系。本课程后面谈论其他关系时，会重用同一套术语。 *)

(** 我们可以用这套术语推广在强可进性定理中做出的观察：
    在这个语言中，正规式与值实际上是同一件事。
    （一般而言未必如此。） *)

Lemma value_is_nf : forall v,
  value v -> normal_form step v.
Proof.
  unfold normal_form. intros v H contra.
  destruct contra. destruct H. inversion H0.
Qed.

Lemma nf_is_value : forall t,
  normal_form step t -> value t.
Proof. (* [strong_progress] 的一个推论…… *)
  unfold normal_form. intros t H.
  assert (G : value t \/ exists t', t --> t').
  { apply strong_progress. }
  destruct G as [G | G].
  - (* l *) apply G.
  - (* r *) contradiction.
Qed.

Corollary nf_same_as_value : forall t,
  normal_form step t <-> value t.
Proof.
  split.
  - apply nf_is_value.
  - apply value_is_nf.
Qed.

(** 为什么这很有趣？

    因为 [value] 是语法概念（由项的书写方式定义），
    而 [normal_form] 是语义概念（由项如何步进定义）。

    这两个概念刻画同一集合的项，可并不显然！ *)

(** 实际上，我们很容易（错误地）写出使它们【不】重合的定义…… *)

(** **** Exercise: 3 stars, standard, optional (value_not_same_as_normal_form1)

    例如，我们可能把 [value] 定义成包含某些尚未归约完的项：

    （即使你不在 Rocq 中做这个练习及接下来的练习，
    也要确保你能想出这样一个项的示例。） *)

Module Temp1.

Inductive value : tm -> Prop :=
  | v_C : forall n, value (C n)
  | v_funny : forall t1 n,
                value (P t1 (C n)).              (* <--- *)

Reserved Notation " t '-->' t' " (at level 40).
Inductive step : tm -> tm -> Prop :=
  | ST_PCC : forall n1 n2,
      P (C n1) (C n2) --> C (n1 + n2)
  | ST_P1 : forall t1 t1' t2,
      t1 --> t1' ->
      P t1 t2 --> P t1' t2
  | ST_P2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      P v1 t2 --> P v1 t2'

  where " t '-->' t' " := (step t t').

Lemma value_not_same_as_normal_form :
  exists v, value v /\ ~ normal_form step v.
Proof.
  (* FILL IN HERE *) Admitted.
End Temp1.

(** [] *)

(** **** Exercise: 2 stars, standard, optional (value_not_same_as_normal_form2)

    或者，我们可能（再次错误地）定义 [step]，使被指定为值的东西
    还能继续归约。 *)

Module Temp2.

Inductive value : tm -> Prop :=
  | v_C : forall n, value (C n).         (* 原始定义 *)

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_Funny : forall n,
      C n --> P (C n) (C 0)                  (* <--- NEW *)
  | ST_PCC : forall n1 n2,
      P (C n1) (C n2) --> C (n1 + n2)
  | ST_P1 : forall t1 t1' t2,
      t1 --> t1' ->
      P t1 t2 --> P t1' t2
  | ST_P2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      P v1 t2 --> P v1 t2'

  where " t '-->' t' " := (step t t').

Lemma value_not_same_as_normal_form :
  exists v, value v /\ ~ normal_form step v.
Proof.
  (* FILL IN HERE *) Admitted.

End Temp2.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (value_not_same_as_normal_form3)

    最后，我们可能定义 [value] 和 [step]，使得存在某个项
    不是值、却也无法在 [step] 关系中步进。
    这样的项称为【卡住|Stuck】的。
    这里它由语义中的错误引起。
    我们也会看到另一些情形：即便在正确的语言定义中，
    允许某些项卡住也是有意义的。 *)

Module Temp3.

Inductive value : tm -> Prop :=
  | v_C : forall n, value (C n).

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_PCC : forall n1 n2,
      P (C n1) (C n2) --> C (n1 + n2)
  | ST_P1 : forall t1 t1' t2,
      t1 --> t1' ->
      P t1 t2 --> P t1' t2

  where " t '-->' t' " := (step t t').

(** （注意 [ST_P2] 缺失了。） *)

Lemma value_not_same_as_normal_form :
  exists t, ~ value t /\ normal_form step t.
Proof.
  (* FILL IN HERE *) Admitted.

End Temp3.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 附加练习 *)

Module Temp4.

(** 这是另一个非常简单的语言。其项不是加法表达式和数，而只是
    布尔值真与假，外加一个条件表达式…… *)

Inductive tm : Type :=
  | tru : tm
  | fls : tm
  | test : tm -> tm -> tm -> tm.

Inductive value : tm -> Prop :=
  | v_tru : value tru
  | v_fls : value fls.

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_IfTrue : forall t1 t2,
      test tru t1 t2 --> t1
  | ST_IfFalse : forall t1 t2,
      test fls t1 t2 --> t2
  | ST_If : forall t1 t1' t2 t3,
      t1 --> t1' ->
      test t1 t2 t3 --> test t1' t2 t3

  where " t '-->' t' " := (step t t').

(** **** Exercise: 1 star, standard, optional (smallstep_bools)

    下列哪些命题是可证的？（这只是思考练习，但作为额外挑战，
    欢迎你在 Rocq 中证明你的答案。） *)

Definition bool_step_prop1 :=
  fls --> fls.

(* FILL IN HERE *)

Definition bool_step_prop2 :=
     test
       tru
       (test tru tru tru)
       (test fls fls fls)
  -->
     tru.

(* FILL IN HERE *)

Definition bool_step_prop3 :=
     test
       (test tru tru tru)
       (test tru tru tru)
       fls
   -->
     test
       tru
       (test tru tru tru)
       fls.

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_smallstep_bools : option (nat*string) := None.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (strong_progress_bool)

    正如我们为加法表达式证明了可进性定理，我们也可以为布尔表达式
    这样做。 *)

Theorem strong_progress_bool : forall t,
  value t \/ (exists t', t --> t').
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (step_deterministic) *)
Theorem step_deterministic : deterministic step.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

Module Temp5.

(** **** Exercise: 2 stars, standard (smallstep_bool_shortcut)

    假设我们想给布尔表达式的步进关系加上【短路|Short Circuit】。
    我们希望它能识别条件的 [then] 与 [else] 分支何时是同一个值
    （[tru] 或 [fls]）。若二者相同，就把整个条件在一步内归约到
    该值，即便守卫尚未归约到值。例如，我们希望这个命题可证：

         test
            (test tru tru tru)
            fls
            fls
     -->
         fls.
*)

(** 为步进关系写一个额外子句来达到这一效果，并证明
    [bool_step_prop4]。 *)

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_IfTrue : forall t1 t2,
      test tru t1 t2 --> t1
  | ST_IfFalse : forall t1 t2,
      test fls t1 t2 --> t2
  | ST_If : forall t1 t1' t2 t3,
      t1 --> t1' ->
      test t1 t2 t3 --> test t1' t2 t3
  (* FILL IN HERE *)

  where " t '-->' t' " := (step t t').

Definition bool_step_prop4 :=
         test
            (test tru tru tru)
            fls
            fls
     -->
         fls.

Example bool_step_prop4_holds :
  bool_step_prop4.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (properties_of_altered_step)

    可以证明，讲义中步进关系的确定性与强可进性定理对上面给出的
    [step] 定义同样成立。

    加入子句 [ST_ShortCircuit] 之后……

    - [step] 关系还是确定的吗？写「是」或「否」，并用一句话
      简要解释你的答案。

      可选：在 Rocq 中证明你的答案正确。 *)

(* FILL IN HERE
   - 强可进性定理成立吗？写「是」或「否」，并用一句话简要解释
     你的答案。

     可选：在 Rocq 中证明你的答案正确。
*)

(* FILL IN HERE
   - 一般而言，如果我们从原步进关系中拿掉一个或多个构造子，
     是否有办法使强可进性失败？写「是」或「否」，并用一句话
     简要解释你的答案。

(* FILL IN HERE *)
*)
(* Do not modify the following line: *)
Definition manual_grade_for_properties_of_altered_step : option (nat*string) := None.
(** [] *)

End Temp5.
End Temp4.

(* ################################################################# *)
(** * 多步归约 *)

(** 到目前为止我们一直在使用【单步归约】关系 [-->]。
    它形式化了执行程序的抽象机的各个步骤。

    我们可以用同一台机器把程序归约到完成，以找出它们产生什么
    最终结果。这可以形式化如下：

    - 首先，我们定义【多步归约|Multi-Step Reduction】关系
      [-->*]。若 [t] 能经任意步数（包括零步）的单步归约到达
      [t']，它就把项 [t] 与 [t'] 联系起来。

    - 然后我们把项 [t] 的「结果」定义为 [t] 能经多步归约到达的
      正规式。 *)

(** 因为我们想在许多不同的单步关系上多次重用多步归约的想法，
    让我们暂停一下，泛化地定义这个概念。

    给定关系 [R]（例如步进关系 [-->]），我们定义新关系 [multi R]，
    称为【[R] 的多步闭包|Multi-Step Closure of [R]】，如下所示。 *)

Inductive multi {X : Type} (R : relation X) : relation X :=
  | multi_refl : forall (x : X), multi R x x
  | multi_step : forall (x y z : X),
                    R x y ->
                    multi R y z ->
                    multi R x z.

(** （在【《逻辑基础》】的 [Rel] 一章和 Rocq 标准库中，
    这个关系叫 [clos_refl_trans_1n]。为可读起见，我们这里给它一个
    更短的名字。） *)

(** 这一定义的效果是，[multi R] 把 [x] 与 [y] 联系起来，如果

       - [x = y]，或
       - [R x y]，或
       - 存在某个非空序列 [z1], [z2], ..., [zn] 使得

           R x z1
           R z1 z2
           ...
           R zn y.

    直观地说，若 [R] 描述单步计算，则 [z1] ... [zn] 是中间步骤。
    它们把我们从 [x] 带到 [y]。 *)

(** 我们用 [-->*] 表示项上的 [multi step] 关系。 *)

Notation " t '-->*' t' " := (multi step t t') (at level 40).

(** 关系 [multi R] 有若干关键性质。

    首先，它显然是【自反|Reflexive】（即 [forall x, multi R x x]）。
    对 [-->*]（即 [multi step]）关系而言，直观上一个项可以通过
    零步归约执行到自身。 *)

(** 其次，它包含 [R]，即单步归约是多步执行的特例。
    （正是这一事实为「[R] 的多步闭包」中「闭包」一词提供了依据。） *)

Theorem multi_R : forall (X : Type) (R : relation X) (x y : X),
    R x y -> (multi R) x y.
Proof.
  intros X R x y H.
  apply multi_step with y.
  - apply H.
  - apply multi_refl.
Qed.

(** 第三，[multi R] 是【传递|Transitive】。 *)

Theorem multi_trans :
  forall (X : Type) (R : relation X) (x y z : X),
      multi R x y  ->
      multi R y z ->
      multi R x z.
Proof.
  intros X R x y z G H.
  induction G.
    - (* multi_refl *) assumption.
    - (* multi_step *)
      apply multi_step with y.
      + assumption.
      + apply IHG. assumption.
Qed.

(** 特别地，对项上的 [multi step] 关系，若 [t1 -->* t2] 且
    [t2 -->* t3]，则 [t1 -->* t3]。 *)

(* ================================================================= *)
(** ** 示例

    这是 [multi step] 关系的一个具体实例： *)

Lemma test_multistep_1:
      P
        (P (C 0) (C 3))
        (P (C 2) (C 4))
   -->*
      C ((0 + 3) + (2 + 4)).
Proof.
  apply multi_step with
            (P (C (0 + 3))
               (P (C 2) (C 4))).
  { apply ST_P1. apply ST_PCC. }
  apply multi_step with
            (P (C (0 + 3))
               (C (2 + 4))).
  { apply ST_P2.
    - apply v_C.
    - apply ST_PCC. }
  apply multi_R.
  apply ST_PCC.
Qed.

(** 这是同一事实的另一个证明，用 [eapply] 避免显式构造所有中间项。 *)

Lemma test_multistep_1':
      P
        (P (C 0) (C 3))
        (P (C 2) (C 4))
  -->*
      C ((0 + 3) + (2 + 4)).
Proof.
  eapply multi_step. { apply ST_P1. apply ST_PCC. }
  eapply multi_step. { apply ST_P2.
                       - apply v_C.
                       - apply ST_PCC. }
  eapply multi_step. { apply ST_PCC. }
  apply multi_refl.
Qed.

(** **** Exercise: 1 star, standard, optional (test_multistep_2) *)
Lemma test_multistep_2:
  C 3 -->* C 3.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (test_multistep_3) *)
Lemma test_multistep_3:
      P (C 0) (C 3)
   -->*
      P (C 0) (C 3).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (test_multistep_4) *)
Lemma test_multistep_4:
      P
        (C 0)
        (P
          (C 2)
          (P (C 0) (C 3)))
  -->*
      P
        (C 0)
        (C (2 + (0 + 3))).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 再谈正规式 *)

(** 若 [t] 在零步或多步内归约到 [t'] 且 [t'] 是正规式，
    我们就说「[t'] 是 [t] 的正规式」。 *)

Definition normal_form_of {X : Type} (R : relation X)  (t t' : X) :=
  ((multi R) t t' /\ normal_form R t').

(** 我们已经看到，对我们语言而言，单步归约是确定的，
    即给定的项至多只能以一种方式步进一次。由此可知，若 [t] 能到达
    某个正规式，则该正规式唯一。

    换句话说，我们实际上可以把 [normal_form t t'] 读作
    「[t'] 是 [t] 的【那个】正规式」。 *)

(** **** Exercise: 3 stars, standard, optional (normal_forms_unique) *)
Theorem normal_forms_unique:
  deterministic (normal_form_of step).
Proof.
  (* 我们建议原样使用这个初始设置！ *)
  unfold deterministic. unfold normal_form_of.
  intros x y1 y2 P1 P2.
  destruct P1 as [P11 P12].
  destruct P2 as [P21 P22].
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 实际上，对这个语言有更强的结论成立。
    【任何】项 [t] 的归约都将在有限步内最终到达正规式。
    也就是 [normal_form_of] 是【全函数】。
    我们说 [step] 关系是【正规化|Normalizing】。
    （对我们将见到的并非所有语言都如此。） *)

Definition normalizing {X : Type} (R : relation X) :=
  forall t, exists t', normal_form_of R t t'.

(** 为了证明 [step] 是正规化的，我们需要几个引理。
    首先我们注意到：若 [t] 在多步内归约到 [t']，那么当 [t] 出现在
    [P] 的第一个参数位置时，[t] 内部同样的归约步序列也是可能的。
    当 [t] 出现在 [P] 的第二个参数位置（且第一个参数是值）时，
    同样如此。 *)

Lemma multistep_congr_1 : forall t1 t1' t2,
     t1 -->* t1' ->
     P t1 t2 -->* P t1' t2.
Proof.
  intros t1 t1' t2 H. induction H.
  - (* multi_refl *) apply multi_refl.
  - (* multi_step *) apply multi_step with (P y t2).
    + apply ST_P1. apply H.
    + apply IHmulti.
Qed.

(** **** Exercise: 2 stars, standard (multistep_congr_2) *)
Lemma multistep_congr_2 : forall v1 t2 t2',
     value v1 ->
     t2 -->* t2' ->
     P v1 t2 -->* P v1 t2'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 有了这些引理，主证明就是直接的归纳。

    【定理】：[step] 函数是正规化的，即对每个 [t] 存在某个 [t']
    使得 [t] 归约到 [t'] 且 [t'] 是正规式。

    【证明草稿】：对项归纳。有两种情况要考虑：

    - 对某个 [n]，[t = C n]。此时 [t] 不能步进，取 [t' = t]。
      左边可由自反性得出，右边则由以下观察得出：(a) 值是正规式
      （由 [nf_same_as_value]），(b) [t] 是值（由 [v_C]）。

    - 对某个 [t1] 和 [t2]，[t = P t1 t2]。由归纳假设，[t1] 与 [t2]
      归约到正规式 [t1'] 与 [t2']。回想正规式就是值
      （由 [nf_same_as_value]）；因此对某个 [n1] 与 [n2]，
      [t1' = C n1] 且 [t2' = C n2]。我们可以用
      [multi_congr_1] 与 [multi_congr_2] 结合 [t1] 和 [t2] 的
      [-->*] 导出式，证明 [P t1 t2] 在多步内归约到
      [t' = C (n1 + n2)]。

      最后，[C (n1 + n2)] 是值，而由 [nf_same_as_value] 它又是
      正规式。[] *)

Theorem step_normalizing :
  normalizing step.
Proof.
  unfold normalizing.
  induction t.
  - (* C case *)
    exists (C n).
    split.
    + (* l *) apply multi_refl.
    + (* r *)
      (* 我们可以用 [rewrite] 处理 "iff" 语句，
           而不只是等式： *)
      apply nf_same_as_value. apply v_C.

  - (* P case *)
    destruct IHt1 as [t1' [Hsteps1 Hnormal1] ].
    destruct IHt2 as [t2' [Hsteps2 Hnormal2] ].
    apply nf_same_as_value in Hnormal1.
    apply nf_same_as_value in Hnormal2.
    destruct Hnormal1 as [n1].
    destruct Hnormal2 as [n2].
    exists (C (n1 + n2)).
    split.
    + (* l *)
      apply multi_trans with (P (C n1) t2).
      * apply multistep_congr_1. apply Hsteps1.
      * apply multi_trans with (P (C n1) (C n2)).
        { apply multistep_congr_2.
          - apply v_C.
          - apply Hsteps2. }
        apply multi_R. apply ST_PCC.
    + (* r *)
      apply nf_same_as_value. apply v_C.
Qed.

(* ================================================================= *)
(** ** 大步与小步的等价性 *)

(** 已经用两种不同方式（大步与小步）定义了这个小程序设计语言的
    【操作语义|Operational Semantics】。
    那么，问问这些定义是否真的定义了同一件事，就很自然！ *)

(** 它们确实定义了同一件事，尽管要花点功夫来表明这一点。
    细节留作练习。

    我们分别考虑两个蕴含方向。 *)

(** **** Exercise: 3 stars, standard (eval__multistep) *)
Theorem eval__multistep : forall t n,
  t ==> n -> t -->* C n.

(** 证明中的关键想法可以从下图看出：

       P t1 t2 -->            (by ST_P1)
       P t1' t2 -->           (by ST_P1)
       P t1'' t2 -->          (by ST_P1)
       ...
       P (C n1) t2 -->        (by ST_P2)
       P (C n1) t2' -->       (by ST_P2)
       P (C n1) t2'' -->      (by ST_P2)
       ...
       P (C n1) (C n2) -->    (by ST_PCC)
       C (n1 + n2)

    形如 [P t1 t2] 的项的多步归约分三个阶段进行：
       - 首先，我们用若干次 [ST_P1] 把 [t1] 归约到正规式。
         它（由 [nf_same_as_value]）必须是形如 [C n1]
         （对某个 [n1]）的项。
       - 接着，我们用若干次 [ST_P2] 把 [t2] 归约到正规式。
         它同样必须是形如 [C n2]（对某个 [n2]）的项。
       - 最后，我们用一次 [ST_PCC] 把 [P (C n1) (C n2)]
         归约到 [C (n1 + n2)]。 *)

(** 为了形式化这一直觉，你需要使用上面的【合同|Congruence】
    引理。你现在可能想复习它们，以便能识别它们何时有用。
    你还需要 [-->*] 的一些基本性质：
    它是自反的、传递的，并包含 [-->]。 *)

Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced, optional (eval__multistep_inf)

    为 [eval__multistep] 写一个详细的非形式化证明版本。

(* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_eval__multistep_inf : option (nat*string) := None.
(** [] *)

(** 对另一个方向，我们需要一个引理，它在单步归约与大步求值之间
    建立联系。 *)

(** **** Exercise: 3 stars, standard (step__eval) *)
Lemma step__eval : forall t t' n,
     t --> t' ->
     t' ==> n ->
     t  ==> n.
Proof.
  intros t t' n Hs. generalize dependent n.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 小步归约蕴含大步求值这一事实现在容易证明。

    证明对埋在假设 [normal_form_of t t'] 中的多步归约序列
    进行归纳。 *)

(** 开始做证明之前，确保你理解了语句。 *)

(** **** Exercise: 3 stars, standard (multistep__eval) *)
Theorem multistep__eval : forall t t',
  normal_form_of step t t' -> exists n, t' = C n /\ t ==> n.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 附加练习 *)

(** **** Exercise: 3 stars, standard, optional (interp_tm)

    回想我们还把项的大步求值定义为函数 [evalF]。证明它与现有语义
    等价。（提示：我们刚证明了 [eval] 与 [multistep] 等价，
    所以从逻辑上讲选哪一个都无关紧要。不过其中一个会比另一个
    更容易！） *)

Theorem evalF_eval : forall t n,
  evalF t = n <-> t ==> n.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 我们分别考虑了算术表达式与条件表达式。这个练习探讨二者
    如何交互。 *)
Module Combined.

Inductive tm : Type :=
  | C : nat -> tm
  | P : tm -> tm -> tm
  | tru : tm
  | fls : tm
  | test : tm -> tm -> tm -> tm.

Inductive value : tm -> Prop :=
  | v_C : forall n, value (C n)
  | v_tru : value tru
  | v_fls : value fls.

Reserved Notation " t '-->' t' " (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_PCC : forall n1 n2,
      P (C n1) (C n2) --> C (n1 + n2)
  | ST_P1 : forall t1 t1' t2,
      t1 --> t1' ->
      P t1 t2 --> P t1' t2
  | ST_P2 : forall v1 t2 t2',
      value v1 ->
      t2 --> t2' ->
      P v1 t2 --> P v1 t2'
  | ST_IfTrue : forall t1 t2,
      test tru t1 t2 --> t1
  | ST_IfFalse : forall t1 t2,
      test fls t1 t2 --> t2
  | ST_If : forall t1 t1' t2 t3,
      t1 --> t1' ->
      test t1 t2 t3 --> test t1' t2 t3

  where " t '-->' t' " := (step t t').

(** 早先我们分别为加法表达式与 if 表达式证明了……

    - 步进关系是确定的，以及

    - 一个强可进性引理，它断言每个项要么是值、要么能步进。

    请为合并后的语言形式化地证明或否证这两条性质。 *)

(** **** Exercise: 3 stars, standard (combined_step_deterministic) *)
Theorem combined_step_deterministic: (deterministic step) \/ ~ (deterministic step).
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, standard (combined_strong_progress) *)
Theorem combined_strong_progress :
  (forall t, value t \/ (exists t', t --> t'))
  \/ ~ (forall t, value t \/ (exists t', t --> t')).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

End Combined.

(* ################################################################# *)
(** * Imp 的小步语义 *)

(** 现在来看一个更严肃的示例：Imp 【操作语义|Operational Semantics】
    的小步版本。 *)

(** 算术表达式与布尔表达式的小步归约关系是我们至今所用微型语言
    的直接扩展。为便于阅读，我们为算术与布尔步进关系引入符号记号
    [-->a] 与 [-->b]。 *)

Inductive aval : aexp -> Prop :=
  | av_num : forall n, aval (ANum n).

(** 我们实际上不打算费心定义布尔值，因为下面 [-->b] 的定义
    不需要它们（为什么？）；不过若我们的语言更复杂一些，
    可能就需要了（为什么？）。 *)


Reserved Notation " a '/' st '-->a' a' "
                  (at level 40, st at next level, left associativity).
Inductive astep (st : state) : aexp -> aexp -> Prop :=
  | AS_Id : forall (i : string),
      i / st -->a ANum (st i)
  | AS_P1 : forall a1 a1' a2,
      a1 / st -->a a1' ->
      <{ a1 + a2 }> / st -->a <{ a1' + a2 }>
  | AS_P2 : forall v1 a2 a2',
      aval v1 ->
      a2 / st -->a a2' ->
      <{ v1 + a2 }>  / st -->a <{ v1 + a2' }>
  | AS_P : forall (v1 v2 : nat),
      <{ v1 + v2 }> / st -->a ANum (v1 + v2)
  | AS_Minus1 : forall a1 a1' a2,
      a1 / st -->a a1' ->
      <{ a1 - a2 }> / st -->a <{ a1' - a2 }>
  | AS_Minus2 : forall v1 a2 a2',
      aval v1 ->
      a2 / st -->a a2' ->
      <{ v1 - a2 }>  / st -->a <{ v1 - a2' }>
  | AS_Minus : forall (v1 v2 : nat),
      <{ v1 - v2 }> / st -->a ANum (v1 - v2)
  | AS_Mult1 : forall a1 a1' a2,
      a1 / st -->a a1' ->
      <{ a1 * a2 }> / st -->a <{ a1' * a2 }>
  | AS_Mult2 : forall v1 a2 a2',
      aval v1 ->
      a2 / st -->a a2' ->
      <{ v1 * a2 }>  / st -->a <{ v1 * a2' }>
  | AS_Mult : forall (v1 v2 : nat),
      <{ v1 * v2 }> / st -->a ANum (v1 * v2)

    where " a '/' st '-->a' a' " := (astep st a a').

Reserved Notation " b '/' st '-->b' b' "
                  (at level 40, st at next level, left associativity).
Inductive bstep (st : state) : bexp -> bexp -> Prop :=
| BS_Eq1 : forall a1 a1' a2,
    a1 / st -->a a1' ->
    <{ a1 = a2 }> / st -->b <{ a1' = a2 }>
| BS_Eq2 : forall v1 a2 a2',
    aval v1 ->
    a2 / st -->a a2' ->
    <{ v1 = a2 }> / st -->b <{ v1 = a2' }>
| BS_Eq : forall (v1 v2 : nat),
    <{ v1 = v2 }> / st -->b
    (if (v1 =? v2) then BTrue else BFalse)
| BS_LtEq1 : forall a1 a1' a2,
    a1 / st -->a a1' ->
    <{ a1 <= a2 }> / st -->b <{ a1' <= a2 }>
| BS_LtEq2 : forall v1 a2 a2',
    aval v1 ->
    a2 / st -->a a2' ->
    <{ v1 <= a2 }> / st -->b <{ v1 <= a2' }>
| BS_LtEq : forall (v1 v2 : nat),
    <{ v1 <= v2 }> / st -->b
    (if (v1 <=? v2) then BTrue else BFalse)
| BS_NotStep : forall b1 b1',
    b1 / st -->b b1' ->
    <{ ~ b1 }> / st -->b <{ ~ b1' }>
| BS_NotTrue  : <{ ~ true }> / st  -->b <{ false }>
| BS_NotFalse : <{ ~ false }> / st -->b <{ true }>
| BS_AndStep : forall b1 b1' b2,
    b1 / st -->b b1' ->
    <{ b1 && b2 }> / st -->b <{ b1' && b2 }>
| BS_AndTrueStep : forall b2 b2',
    b2 / st -->b b2' ->
    <{ true && b2 }> / st -->b <{ true && b2' }>
| BS_AndFalse : forall b2,
    <{ false && b2 }> / st -->b <{ false }>
| BS_AndTrueTrue  : <{ true && true  }> / st -->b <{ true }>
| BS_AndTrueFalse : <{ true && false }> / st -->b <{ false }>

where " b '/' st '-->b' b' " := (bstep st b b').

(** 命令的语义才是真正有趣的部分。我们需要两个小技巧让它工作：

       - 我们用 [skip] 作「命令值」，即已到达正规式的命令。

            - 赋值命令归约到 [skip]（以及更新后的状态）。

            - 串连命令等待其左侧子命令归约到 [skip]，然后把它丢弃，
              使归约得以在右侧子命令上继续。

       - 我们把 [while] 命令通过变换成一个条件后接同一个 [while]，
         来归约一步。 *)

(** （还有别的办法达到后一技巧的效果。但它们都有一个共同点：
    当循环体的一份副本正在被归约时，原来的 [while] 命令被藏在
    某处。） *)

Reserved Notation " t '/' st '-->' t' '/' st' "
                  (at level 40, st at next level, t' at next level, left associativity).
Inductive cstep : (com * state) -> (com * state) -> Prop :=
  | CS_AsgnStep : forall st i a1 a1',
      a1 / st -->a a1' ->
      <{ i := a1 }> / st --> <{ i := a1' }> / st
  | CS_Asgn : forall st i (n : nat),
      <{ i := n }> / st --> <{ skip }> / (i !-> n ; st)
  | CS_SeqStep : forall st c1 c1' st' c2,
      c1 / st --> c1' / st' ->
      <{ c1 ; c2 }> / st --> <{ c1' ; c2 }> / st'
  | CS_SeqFinish : forall st c2,
      <{ skip ; c2 }> / st --> c2 / st
  | CS_IfStep : forall st b1 b1' c1 c2,
      b1 / st -->b b1' ->
      <{ if b1 then c1 else c2 end }> / st
      -->
      <{ if b1' then c1 else c2 end }> / st
  | CS_IfTrue : forall st c1 c2,
      <{ if true then c1 else c2 end }> / st --> c1 / st
  | CS_IfFalse : forall st c1 c2,
      <{ if false then c1 else c2 end }> / st --> c2 / st
  | CS_While : forall st b1 c1,
      <{ while b1 do c1 end }> / st
      -->
      <{ if b1 then c1; while b1 do c1 end else skip end }> / st

  where " t '/' st '-->' t' '/' st' " := (cstep (t,st) (t',st')).

(* ################################################################# *)
(** * 并发 Imp *)

(** 最后，为了展示这种定义风格的威力，我们给 Imp 增添一种新的
    命令形式：它并行运行两个子命令，并在二者都终止时终止。
    为反映调度的不可预测性，子命令的动作可以按任意顺序交错执行。
    但它们共享同一内存，并可通过读写同一变量来通信。 *)

(** 例如：
     - 这个程序在一个线程中把 [X] 置为 [0]、在另一个中置为 [1]。
       最终 [X] 为 [0] 或 [1] 之一：

          X := 0 || X := 1

     - 这个程序最终使 [X] 为 [0]、[1]、[2] 或 [3] 之一：

          X := 0; (X := X+2 || X := X+1 || X := 0)
*)

Module CImp.

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CPar : com -> com -> com.         (* <--- NEW: c1||c2 *)

Notation "x '||' y" := (CPar x y)
  (in custom com at level 100, right associativity,
    format "'[v'   x '/' '||' '/ '  y ']'").
Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

Inductive cstep : (com * state)  -> (com * state) -> Prop :=
    (* Old part: *)
  | CS_AsgnStep : forall st i a1 a1',
      a1 / st -->a a1' ->
      <{ i := a1 }> / st --> <{ i := a1' }> / st
  | CS_Asgn : forall st i (n : nat),
      <{ i := n }> / st --> <{ skip }> / (i !-> n ; st)
  | CS_SeqStep : forall st c1 c1' st' c2,
      c1 / st --> c1' / st' ->
      <{ c1 ; c2 }> / st --> <{ c1' ; c2 }> / st'
  | CS_SeqFinish : forall st c2,
      <{ skip ; c2 }> / st --> c2 / st
  | CS_IfStep : forall st b1 b1' c1 c2,
      b1 / st -->b b1' ->
      <{ if b1 then c1 else c2 end }> / st
      -->
      <{ if b1' then c1 else c2 end }> / st
  | CS_IfTrue : forall st c1 c2,
      <{ if true then c1 else c2 end }> / st --> c1 / st
  | CS_IfFalse : forall st c1 c2,
      <{ if false then c1 else c2 end }> / st --> c2 / st
  | CS_While : forall st b1 c1,
      <{ while b1 do c1 end }> / st
      -->
      <{ if b1 then c1; while b1 do c1 end else skip end }> / st
    (* New part: *)
  | CS_Par1 : forall st c1 c1' c2 st',
      c1 / st --> c1' / st' ->
      <{ c1 || c2 }> / st --> <{ c1' || c2 }> / st'
  | CS_Par2 : forall st c1 c2 c2' st',
      c2 / st --> c2' / st' ->
      <{ c1 || c2 }> / st --> <{ c1 || c2' }> / st'
  | CS_ParDone : forall st,
      <{ skip || skip }> / st --> <{ skip }> / st

  where " t '/' st '-->' t' '/' st' " := (cstep (t,st) (t',st')).

Notation " t '/' st '-->*' t' '/' st' " :=
   (multi cstep  (t,st) (t',st'))
   (at level 40, st at next level, t' at next level, left associativity).

(** 这个语言的众多有趣性质之一是：下列程序可以停机，且停机时
    变量 [X] 被置为任意值。 *)

Definition par_loop : com :=
  <{
      Y := 1
    ||
      while (Y = 0) do X := X + 1 end
   }>.

(** 特别地，它可以停机时把 [X] 置为 [0]： *)

Example par_loop_example_0:
  exists st',
       par_loop / empty_st  -->* <{skip}> / st'
    /\ st' X = 0.
Proof.
  unfold par_loop.
  eexists. split.
  - eapply multi_step.
    + apply CS_Par1.  apply CS_Asgn.
    + eapply multi_step.
      * apply CS_Par2. apply CS_While.
      * eapply multi_step.
        -- apply CS_Par2. apply CS_IfStep.
           apply BS_Eq1. apply AS_Id.
        -- eapply multi_step.
           ++ apply CS_Par2. apply CS_IfStep.
              apply BS_Eq.
           ++ simpl. eapply multi_step.
              ** apply CS_Par2. apply CS_IfFalse.
              ** eapply multi_step.
               --- apply CS_ParDone.
               --- eapply multi_refl.
  - reflexivity.
Qed.

(** 它也可以停机时把 [X] 置为 [2]： *)

(** 下面的证明特别「深」，它们要求按特定策略跟随小步语义才能
    展现出所需行为。因此，用「强制子弹」来写它们有点别扭。
    尽管如此，我们还是保留它们，因为它们强调了：
    小步语义下一次求值的见证，其规模与所走步数成正比。
    写一些能帮助自动构造这类证明的 Rocq 策略会是个有趣的练习，
    但这样的策略需要在众多可能性中「搜索」。 *)

Example par_loop_example_2:
  exists st',
       par_loop / empty_st -->* <{skip}> / st'
    /\ st' X = 2.
Proof.
  unfold par_loop.
  eexists. split.
  - eapply multi_step.
    + apply CS_Par2. apply CS_While.
    + eapply multi_step.
      * apply CS_Par2. apply CS_IfStep.
        apply BS_Eq1. apply AS_Id.
      * eapply multi_step.
        -- apply CS_Par2. apply CS_IfStep.
           apply BS_Eq.
        -- simpl. eapply multi_step.
           ++ apply CS_Par2. apply CS_IfTrue.
           ++ eapply multi_step.
              ** apply CS_Par2. apply CS_SeqStep.
                 apply CS_AsgnStep. apply AS_P1. apply AS_Id.
              ** eapply multi_step.
                 --- apply CS_Par2. apply CS_SeqStep.
                     apply CS_AsgnStep. apply AS_P.
                 --- eapply multi_step.
                     +++ apply CS_Par2. apply CS_SeqStep.
                         apply CS_Asgn.
                     +++ eapply multi_step.
                         *** apply CS_Par2. apply CS_SeqFinish.
                         *** eapply multi_step.
                             ---- apply CS_Par2. apply CS_While.
                             ---- eapply multi_step.
                                  ++++ apply CS_Par2. apply CS_IfStep.
                                       apply BS_Eq1. apply AS_Id.
                                  ++++ eapply multi_step.
                                       **** apply CS_Par2. apply CS_IfStep.
                                            apply BS_Eq.
                                       **** simpl.
                                            eapply multi_step.
                                            ----- apply CS_Par2. apply CS_IfTrue.
                                            ----- eapply multi_step.
                                            +++++ apply CS_Par2. apply CS_SeqStep.
                                            apply CS_AsgnStep. apply AS_P1. apply AS_Id.
                                            +++++ eapply multi_step.
                                            ***** apply CS_Par2. apply CS_SeqStep.
                                            apply CS_AsgnStep. apply AS_P.
                                            ***** eapply multi_step.
                                            ------ apply CS_Par2. apply CS_SeqStep.
                                            apply CS_Asgn.
                                            ------ eapply multi_step.
                                            ++++++ apply CS_Par1. apply CS_Asgn.
                                            ++++++ eapply multi_step.
                                            ****** apply CS_Par2. apply CS_SeqFinish.
                                            ****** eapply multi_step.
                                            ------- apply CS_Par2. apply CS_While.
                                            ------- eapply multi_step.
                                            +++++++ apply CS_Par2. apply CS_IfStep.
                                            apply BS_Eq1. apply AS_Id.
                                            +++++++ eapply multi_step.
                                            ******* apply CS_Par2. apply CS_IfStep.
                                            apply BS_Eq.
                                            ******* simpl. eapply multi_step.
                                            -------- apply CS_Par2. apply CS_IfFalse.
                                            -------- eapply multi_step.
                                            ++++++++ apply CS_ParDone.
                                            ++++++++ eapply multi_refl.
  - reflexivity. Qed.

(** 更一般地…… *)

(** **** Exercise: 3 stars, standard, optional (par_body_n__Sn) *)
Lemma par_body_n__Sn : forall n st,
  st X = n /\ st Y = 0 ->
  par_loop / st -->* par_loop / (X !-> S n ; st).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (par_body_n) *)
Lemma par_body_n : forall n st,
  st X = 0 /\ st Y = 0 ->
  exists st',
    par_loop / st -->*  par_loop / st' /\ st' X = n /\ st' Y = 0.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** ……上面的循环可以在 [X] 为任意值时退出。 *)

Theorem par_loop_any_X:
  forall n, exists st',
    par_loop / empty_st -->*  <{skip}> / st'
    /\ st' X = n.
Proof.
  intros n.
  destruct (par_body_n n empty_st).
  - split; reflexivity.
  - rename x into st.
  inversion H as [H' [HX HY] ]; clear H.
  exists (Y !-> 1 ; st). split.
    + eapply multi_trans with (par_loop,st).
      * apply H'.
      * eapply multi_step.
        -- apply CS_Par1. apply CS_Asgn.
        -- eapply multi_step.
           ++ apply CS_Par2. apply CS_While.
           ++ eapply multi_step.
              ** apply CS_Par2. apply CS_IfStep.
                 apply BS_Eq1. apply AS_Id.
              ** rewrite t_update_eq.
                 eapply multi_step.
                 --- apply CS_Par2. apply CS_IfStep.
                     apply BS_Eq.
                 --- simpl. eapply multi_step.
                     +++ apply CS_Par2. apply CS_IfFalse.
                     +++ eapply multi_step.
                         *** apply CS_ParDone.
                         *** apply multi_refl.
    + rewrite t_update_neq.
      * assumption.
      * intro X; inversion X.
Qed.

End CImp.

(* ################################################################# *)
(** * 小步堆栈机 *)

(** 我们的最后一个示例是【《逻辑基础》】[Imp] 一章中
    堆栈机示例的小步语义。 *)

Definition stack := list nat.
Definition prog  := list sinstr.

Inductive stack_step (st : state) : prog * stack -> prog * stack -> Prop :=
  | SS_Push : forall stk n p,
    stack_step st (SPush n :: p, stk)      (p, n :: stk)
  | SS_Load : forall stk i p,
    stack_step st (SLoad i :: p, stk)      (p, st i :: stk)
  | SS_P : forall stk n m p,
    stack_step st (SPlus :: p, n::m::stk)  (p, (m+n)::stk)
  | SS_Minus : forall stk n m p,
    stack_step st (SMinus :: p, n::m::stk) (p, (m-n)::stk)
  | SS_Mult : forall stk n m p,
    stack_step st (SMult :: p, n::m::stk)  (p, (m*n)::stk).

Theorem stack_step_deterministic : forall st,
  deterministic (stack_step st).
Proof.
  unfold deterministic. intros st x y1 y2 H1 H2.
  induction H1; inversion H2; reflexivity.
Qed.

Definition stack_multistep st := multi (stack_step st).

(** **** Exercise: 3 stars, advanced (compiler_is_correct)

    回想【《逻辑基础》】[Imp] 一章中给出的 [aexp] 的
    [compile] 定义。我们现在想证明 [s_compile] 相对于堆栈机是
    正确的。

    把你在 Imp 中的 [s_compile] 定义复制到这里。
    然后陈述：按堆栈机小步语义，何为编译器正确。
    最后证明它。 *)

(* ……把你的 s_compile 定义放在这里…… *)

Definition compiler_is_correct_statement : Prop
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem compiler_is_correct : compiler_is_correct_statement.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 旁论：[normalize] 策略 *)

(** 在 Rocq 中试验编程语言定义时，我们常常想看某个具体项
    步进到什么。也就是想为形如 [t -->* t'] 的目标找证明，
    其中 [t] 是完全具体的项，而 [t'] 未知。
    这些证明手工做起来相当乏味。
    例如考虑用小步关系 [astep] 归约一个算术表达式。 *)

Example step_example1 :
  (P (C 3) (P (C 3) (C 4)))
  -->* (C 10).
Proof.
  apply multi_step with (P (C 3) (C 7)).
  - apply ST_P2.
    + apply v_C.
    + apply ST_PCC.
  - apply multi_step with (C 10).
    + apply ST_PCC.
    + apply multi_refl.
Qed.

(** 证明一个项正规化到另一个，必须反复应用 [multi_step] 直到项到达
    正规式。幸运的是，中间步骤的子证明足够简单，配上适当提示后
    [auto] 就能解决。 *)

Hint Constructors step value : core.
Example step_example1' :
  (P (C 3) (P (C 3) (C 4)))
  -->* (C 10).
Proof.
  eapply multi_step; auto. simpl.
  eapply multi_step; auto. simpl.
  apply multi_refl.
Qed.

(** 下面的自定义 [Tactic Notation] 定义捕捉了这一模式。此外，
    在每步之前我们打印当前目标，以便跟踪项是如何被归约的。 *)

Tactic Notation "print_goal" :=
  match goal with |- ?x => idtac x end.

Tactic Notation "normalize" :=
  repeat (print_goal; eapply multi_step ;
            [ (eauto 10; fail) | simpl]);
  apply multi_refl.

Example step_example1'' :
  (P (C 3) (P (C 3) (C 4)))
  -->* (C 10).
Proof.
  normalize.
  (* [normalize] 策略中的 [print_goal] 显示出表达式
     如何归约的轨迹……
         (P (C 3) (P (C 3) (C 4)) -->* C 10)
         (P (C 3) (C 7) -->* C 10)
         (C 10 -->* C 10)
  *)
Qed.

(** [normalize] 策略还提供了一种计算项的正规式的简单办法：
    从带存在绑定变量的目标出发。 *)

Example step_example1''' : exists e',
  (P (C 3) (P (C 3) (C 4)))
  -->* e'.
Proof.
  eexists. normalize.
Qed.
(** 这次的轨迹是：

       (P (C 3) (P (C 3) (C 4)) -->* ?e')
       (P (C 3) (C 7) -->* ?e')
       (C 10 -->* ?e')

   其中 [?e'] 是 eapply 「猜出」的变量。 *)

(** **** Exercise: 1 star, standard (normalize_ex) *)
Theorem normalize_ex : exists e',
  (P (C 3) (P (C 2) (C 1)))
  -->* e' /\ value e'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (normalize_ex')

    作为对比，用 [apply] 而非 [eapply] 来证明它。 *)

Theorem normalize_ex' : exists e',
  (P (C 3) (P (C 2) (C 1)))
  -->* e' /\ value e'.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* 2026-11-26 15:07 *)
