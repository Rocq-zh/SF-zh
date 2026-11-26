(** * UseTactics: Rocq 策略库轻松入门 *)

(* 本章由 Arthur Chargueraud 编写并维护 *)

(** Rocq 自带一批内建【策略|Tactic】，如 [reflexivity]、[intros]、
    [inversion] 等。虽然仅用这些策略也能完成证明，但使用一套更强大的
    策略可以显著提升效率。本章介绍若干此类实用策略，它们由于种种原因
    尚未在 Rocq 中默认提供。这些策略定义于 [LibTactics.v] 文件中。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".

From Stdlib Require Import Arith.

From PLF Require Maps.
From PLF Require Stlc.
From PLF Require Types.
From PLF Require Smallstep.
From PLF Require LibTactics.
From PLF Require Equiv.
From PLF Require References.
From PLF Require Hoare.
From PLF Require Sub.

Import LibTactics.

(** 备注：SSReflect 是另一个提供强大策略的软件包。
    「LibTactics」与「SSReflect」有两点不同：
        - 「SSReflect」主要为证明数学定理而开发，而「LibTactics」
          主要为证明编程语言相关的定理而开发。特别是，「LibTactics」
          提供了一批「SSReflect」中没有对应物的实用策略。
        - 「SSReflect」彻底重新设计了策略的呈现方式，而「LibTactics」
          大体沿用 Rocq 策略的传统呈现，只是额外提供了一批策略。
          因此，「LibTactics」大概比「SSReflect」更容易上手。 *)

(** 本章是一篇教程，聚焦「LibTactics」库中最实用的功能，
    并不打算介绍其全部功能。策略的详细规格见源文件 [LibTactics.v]。
    更多文档与演示见 {https://www.chargueraud.org/softs/tlc/}。 *)

(** 本教程中的策略均取材于《软件基础》核心章节的示例。
    为了说明同一策略的各种用法，我们用一个能复制当前目标的策略作演示。
    更准确地说，[dup] 产生当前【目标|Goal】的两份拷贝，
    而 [dup n] 产生 [n] 份拷贝。 *)

(* ################################################################# *)
(** * 用于命名与执行反演的策略 *)

(** 本节介绍下列策略：
    - [introv]，更高效地为假设命名；
    - [inverts]，改进 [inversion] 策略。 *)

(* ================================================================= *)
(** ** 策略 [introv] *)

Module IntrovExamples.

Import Maps.
Import Imp.
Import Equiv.
Import Stlc.
(** 策略 [introv] 能自动引入定理的【变量|Variable】，
    并显式地为涉及的【假设|Hypothesis】命名。在接下来的示例中，
    确定性定理陈述里涉及的变量 [c]、[st]、[st1] 与 [st2]
    无需显式命名，因为它们的名字已在【引理|Lemma】陈述中给出。
    相反，为两个假设提供名字是很有用的，
    我们分别称它们为 [E1] 与 [E2]。 *)

Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  introv E1 E2. (* 原为 [intros c st st1 st2 E1 E2] *)
Abort.

(** 当没有需要命名的假设时，可以不带任何参数调用 [introv]。 *)

Theorem dist_exists_or : forall (X:Type) (P Q : X -> Prop),
  (exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x).
Proof.
  introv. (* 原为 [intros X P Q] *)
Abort.

(** 策略 [introv] 也适用于 [forall] 与 [->] 交叠的陈述。 *)

Theorem ceval_deterministic': forall c st st1,
  (st =[ c ]=> st1) ->
  forall st2,
  (st =[ c ]=> st2) ->
  st1 = st2.
Proof.
  introv E1 E2. (* 原为 [intros c st st1 E1 st2 E2] *)
Abort.

(** 与 [intros] 的参数一样，[introv] 的参数
    也可以是结构化的模式。 *)

Theorem exists_impl: forall X (P : X -> Prop) (Q : Prop) (R : Prop),
  (forall x, P x -> Q) ->
  ((exists x, P x) -> Q).
Proof.
  introv [x H2]. eauto.
  (* 与 [intros X P Q R H1 [x H2].] 相同，而后者本身是
     [intros X P Q R H1 H2. destruct H2 as [x H2].] 的简写 *)
Qed.

(** 备注：即使需要展开定义才能显出假设，策略 [introv] 也有效。 *)

End IntrovExamples.

(* ================================================================= *)
(** ** 策略 [inverts] *)

Module InvertsExamples.
Import Maps.
Import Imp.
Import Equiv.

(** Rocq 的【反演|Inversion】策略有三点不尽人意。
    首先，它产生一堆等式，而人们通常想用 [subst] 把它们替换掉。
    其次，它为假设引入无意义的名字。
    第三，调用 [inversion H] 不会把 [H] 从【语境|Context】中移除，
    尽管大多数情况下假设被反演之后就不再需要了。
    策略 [inverts] 解决了这三个问题，
    它意在代替 [inversion] 策略使用。 *)

(** 下面的示例说明策略 [inverts H] 的行为大体如同 [inversion H]，
    不同之处是它会做若干替换，
    以消去 [inversion] 所产生的那些平凡等式。 *)

Theorem skip_left: forall c,
  cequiv <{skip; c}> c.
Proof.
  introv. split; intros H.
  dup. (* 复制目标以便比较 *)
  (* 原为…… *)
  - inversion H. subst. inversion H2. subst. assumption.
  (* 现在…… *)
  - inverts H. inverts H2. assumption.
Abort.

(** 接下来是一个稍更有趣的示例。 *)

Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  introv E1 E2. generalize dependent st2.
  induction E1; intros st2 E2.
  admit. admit. (* 略过一些基本情形 *)
  dup. (* 复制目标以便比较 *)
  (* 原为：*)
  - inversion E2. subst. admit.
  (* 现在：*)
  - inverts E2. admit.
Abort.

(** 策略 [inverts H as.] 与 [inverts H] 类似，
    不同之处是所产生的变量与假设被放进目标而非语境中。
    这一策略允许用 [intros] 或 [introv]
    显式地为这些新变量与假设命名。 *)

Theorem ceval_deterministic': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  introv E1 E2. generalize dependent st2.
  induction E1; intros st2 E2;
    inverts E2 as.
  - (* E_Skip *) reflexivity.
  - (* E_Asgn *)
    (* 注意变量 [n] 不会被自动替换，因为与 [inversion E2; subst]
       不同，策略 [inverts E2] 不会替换反演执行之前已有的等式 *)
    (* 新增：*) subst n.
    reflexivity.
  - (* E_Seq *)
    (* 这里新生成的变量可以用 intros 引入，从而赋予有意义的名字，
       例如用 [st3] 而非 [st'0] *)
    (* 新增：*) intros st3 Red1 Red2.
    assert (st' = st3) as EQ1.
    { (* 断言的证明 *) apply IHE1_1; assumption. }
    subst st3.
    apply IHE1_2. assumption.
  (* E_IfTrue *)
  - (* b1 求值为真 *)
    (* 像这样简单的情形无需赋予有意义的名字，直接用 [intros] 即可 *)
    (* 新增：*) intros.
    apply IHE1. assumption.
  - (* b1 求值为假（矛盾） *)
    (* 新增：*) intros.
    rewrite H in H5. inversion H5.
  (* 其余情形类似 *)
Abort.

(** 在调用 [inversion] 只产生单个【子目标|Subgoal】的特殊情形下，
    可以用语法 [inverts H as H1 H2 H3]
    来调用 [inverts] 并把新假设命名为 [H1]、[H2] 与 [H3]。
    换言之，策略 [inverts H as H1 H2 H3]
    等价于 [inverts H as; introv H1 H2 H3]。下面是一例。 *)

Theorem skip_left': forall c,
  cequiv <{ skip ; c}> c.
Proof.
  introv. split; intros H.
  inverts H as U V. (* 新假设命名为 [U] 与 [V] *)
  inverts U. assumption.
Abort.

End InvertsExamples.

(** 下面是一个更复杂的示例。特别是，
    这个示例说明被反演的假设的名字可以重复使用。 *)

Module InvertsExamples1.
Import Types.
Import Stlc.
Import STLC.
Import Maps.

Example typing_nonexample_1 :
  ~ exists T,
     <{ empty |--
        \x:Bool,
            \y:Bool,
               (x y) \in
        T }>.
Proof.
  dup 3.

  (* 旧证明：*)
  -  intros Hc. destruct Hc as [T Hc].
  inversion Hc; subst; clear Hc.
  inversion H4; subst; clear H4.
  inversion H5; subst; clear H5 H4.
  inversion H2; subst; clear H2.
  discriminate H1.

  (* 新证明：*)
  - intros C. destruct C.
  inverts H as H1.
  inverts H1 as H2.
  inverts H2 as H3 H4.
  inverts H3 as H5.
  inverts H5.

  (* 新证明的另一种写法：*)
  - intros C. destruct C.
  inverts H as H.
  inverts H as H.
  inverts H as H1 H2.
  inverts H1 as H1.
  inverts H1.
Qed.

End InvertsExamples1.

(** 注：在极少数需要对假设 [H] 做反演却不把 [H] 清出语境的情形，
    可以使用策略 [inverts keep H]，
    其中关键字 [keep] 表示该假设应当保留在语境中。 *)

(* ################################################################# *)
(** * 处理 n 元联结词的策略 *)

(** 由于 Rocq 用二元构造子 [/\] 与 [\/] 编码【合取|Conjunction】与
    【析取|Disjunction】，处理 [N] 个事实的合取或析取
    有时会相当繁琐。为此，「LibTactics」提供了
    直接支持 n 元合取与析取的策略，
    也直接支持 n 元【存在量化|Existential Quantification】。 *)

(** 本节介绍下列策略：
    - [splits]，分解 n 元合取；
    - [branch]，分解 n 元析取。 *)

Module NaryExamples.
  Import References.
  Import Smallstep.
  Import STLCRef.

(* ================================================================= *)
(** ** 策略 [splits] *)

(** 策略 [splits] 作用于由 [n] 个命题构成的合取目标，
    并产生 [n] 个子目标。例如，
    它把目标 [G1 /\ G2 /\ G3] 分解为
    [G1]、[G2] 与 [G3] 这三个子目标。 *)

Lemma demo_splits : forall n m,
  n > 0 /\ n < m /\ m < n+10 /\ m <> 3.
Proof.
  intros. splits.
Abort.

(** 注意 [splits] 不如 [repeat split] 激进，
    后者可能出人意料地展开谓词。 *)

(* ================================================================= *)
(** ** 策略 [branch] *)

(** 策略 [branch k] 可用于证明 n 元析取。
    例如，若目标形如 [G1 \/ G2 \/ G3]，
    策略 [branch 2] 只留下 [G2] 作为子目标。
    下面的示例演示 [branch] 策略的行为。 *)

Lemma demo_branch : forall n m,
  n < m \/ n = m \/ m < n.
Proof.
  intros.
  destruct (lt_eq_lt_dec n m) as [ [H1|H2]|H3].
  - branch 1. apply H1.
  - branch 2. apply H2.
  - branch 3. apply H3.
Qed.

End NaryExamples.

(* ################################################################# *)
(** * 处理等式的策略 *)

(** 与其他交互式证明助理相比，Rocq 的一大弱点是
    对等式推理的支持相对薄弱。接下来描述的策略
    旨在简化操作等式的【证明脚本|Proof Script】片段。 *)

(** 本节介绍下列策略：
    - [asserts_rewrite]，引入一条用于【改写|Rewrite】的等式；
    - [fequals]，改进 [f_equal] 策略；
    - [applys_eq]，利用假设 [P x z] 证明 [P x y]，
      自动生成等式 [y = z] 作为子目标。 *)

Module EqualityExamples.

(* ================================================================= *)
(** ** 策略 [asserts_rewrite] *)

(** 策略 [asserts_rewrite] 是 [replace] 的增强版本。
    调用 [asserts_rewrite (E1 = E2)] 首先产生目标 [E1 = E2]，
    然后在目标中把 [E1] 替换为 [E2]。 *)

Theorem mult_0_plus : forall n m : nat,
  (0 + n) * m = n * m.
Proof.
  dup.
  (* 旧证明：*)
  intros n m.
  assert (H: 0 + n = n). reflexivity. rewrite -> H.
  reflexivity.

  (* 新证明：*)
  intros n m.
  asserts_rewrite (0 + n = n).
    reflexivity. (* 子目标 [0+n = n] *)
    reflexivity. (* 子目标 [n*m = n*m] *)
Qed.

(** 与 [replace] 不同，策略 [asserts_rewrite]
    可以接受一条引理陈述作为参数。
    例如，可以写 [asserts_rewrite (forall a b, a*(S b) = a*b+a)]。
    当 [a] 与 [b] 是大项时这种表述很有用，
    因为无需重复写出它们的陈述。 *)

Theorem mult_0_plus'' : forall u v w x y z: nat,
  (u + v) * (S (w * x + y)) = z.
Proof.
  intros. asserts_rewrite (forall a b, a*(S b) = a*b+a).
    (* 第一个子目标：[forall a b, a*(S b) = a*b+a] *)
    (* 第二个子目标：[(u + v) * (w * x + y) + (u + v) = z] *)
Abort.

(** 语法 [asserts_rewrite (E1 = E2) in H] 允许在假设 [H] 中
    而非在目标中改写。策略 [cuts_rewrite] 与 [asserts_write] 类似，
    只是所产生的两个子目标顺序相反。 *)

(* ================================================================= *)
(** ** 策略 [fequals] *)

(** 策略 [fequals] 与 [f_equal] 类似，
    不同之处是它会直接消除所产生的所有平凡子目标。
    此外，[fequals] 对元组之间的等式有更好的处理。 *)

Lemma demo_fequals : forall (a b c d e : nat) (f : nat->nat->nat->nat->nat),
  a = 1 ->
  b = e ->
  e = 2 ->
  f a b c d = f 1 2 c 4.
Proof.
  intros. fequals.
  (* 子目标 [a = 1]、[b = 2] 与 [c = c] 已证，剩下 [d = 4] *)
Abort.

(* ================================================================= *)
(** ** 策略 [applys_eq] *)

(** 策略 [applys_eq] 是 [eapply] 的一个变体，
    它会为无法归一的子项引入等式。
    例如，假设目标是命题 [P x y]，
    并且我们有断言 [P x z] 成立的假设 [H]。
    我们已知可以证明 [y] 等于 [z]。
    于是可以调用策略 [assert_rewrite (y = z)]
    把目标改为 [P x z]，但这需要复制粘贴 [y] 与 [z] 的值。
    而用策略 [applys_eq]，我们可以调用 [applys_eq H]，
    它证明目标并只留下子目标 [y = z]。 *)

Axiom big_expression_using : nat->nat. (* 示例中用到 *)

Lemma demo_applys_eq_1 : forall (P:nat->nat->Prop) x y z,
  P x (big_expression_using z) ->
  P x (big_expression_using y).
Proof.
  introv H. dup.

  (* 旧证明：*)
  assert (Eq: big_expression_using y = big_expression_using z).
    admit. (* 假定我们总能以某种方式证明这个等式。 *)
  rewrite Eq. apply H.

  (* 新证明：*)
  applys_eq H.
    admit. (* 假定我们总能以某种方式证明这个等式。 *)
Abort.

(** 当两个参数不匹配时，策略 [applys_eq] 会产生两条等式。
    看下面的示例。 *)

Lemma demo_applys_eq_2 : forall (P:nat->nat->Prop) x1 x2 y1 y2,
  P (big_expression_using x2) (big_expression_using y2) ->
  P (big_expression_using x1) (big_expression_using y1).
Proof.
  introv H. applys_eq H.
  (* 产生两个子目标：
     [big_expression_using x1 = big_expression_using x2]
     [big_expression_using y1 = big_expression_using y2] *)
Abort.

End EqualityExamples.

(* ################################################################# *)
(** * 一些便利的简写 *)

(** 本节介绍若干能让证明脚本更简短、更易读的策略：
    - [unfolds]（不带参数），展开头部定义；
    - [false]，把目标替换为 [False]；
    - [gen]，作为 [generalize dependent] 的简写；
    - [admits]，为一条已承认的事实命名；
    - [admit_rewrite]，用一条已承认的等式进行改写；
    - [admit_goal]，跳过「某序数递减」的论证，
      以便搭建归纳证明；
    - [sort]，把所有命题移到底部，从而重排证明语境。 *)

(* ================================================================= *)
(** ** 策略 [unfolds] *)

Module UnfoldsExample.
  Import Hoare.

(** 策略 [unfolds]（不带任何参数）展开目标的头部常量。
    这样就无需显式写出该常量的名字。 *)

Lemma bexp_eval_true : forall b st,
  beval st b = true ->
  (bassertion b) st.
Proof.
  intros b st Hbe. dup.

  (* 旧证明：*)
  unfold bassertion. assumption.

  (* 新证明：*)
  unfolds. assumption.
Qed.

(** 注：与可能展开多个常量的 [hnf] 策略不同，
    [unfolds] 只做一步展开。 *)

(** 注：策略 [unfolds in H] 可用于展开假设 [H] 的头部定义。 *)

End UnfoldsExample.

(* ================================================================= *)
(** ** 策略 [false] 与 [tryfalse] *)

(** 策略 [false] 可用于把任意目标替换为 [False]。
    简言之，它是 [exfalso] 的简写。
    此外，若目标含有荒谬的假设（如 [False] 或 [0 = S n]），
    或含有矛盾的假设（如 [x = true] 与 [x = false]），
    [false] 也能证明该目标。 *)

Lemma demo_false : forall n,
  S n = 1 ->
  n = 0.
Proof.
  intros. destruct n. reflexivity. false.
Qed.

(** 策略 [false] 可以带一个参数：
    [false H] 把目标替换为 [False]，然后应用 [H]。 *)

Lemma demo_false_arg :
  (forall n, n < 0 -> False) ->
  3 < 0 ->
  4 < 0.
Proof.
  intros H L. false H. apply L.
Qed.

(** 策略 [tryfalse] 是 [try solve [false]] 的简写：
    它尝试在目标中寻找矛盾。
    [tryfalse] 策略通常在【分类讨论|Case Analysis】之后调用。 *)

Lemma demo_tryfalse : forall n,
  S n = 1 ->
  n = 0.
Proof.
  intros. destruct n; tryfalse. reflexivity.
Qed.

(* ================================================================= *)
(** ** 策略 [gen] *)

(** 策略 [gen] 是 [generalize dependent] 的简写，
    可一次接受多个参数。该策略的调用形式为 [gen x y z]。 *)

Module GenExample.
  Import Stlc.
  Import STLC.
  Import Maps.

Lemma substitution_preserves_typing : forall Gamma x U t v T,
  <{ x |-> U ; Gamma |-- t \in T }> ->
  <{ empty |-- v \in U }>  ->
  <{ Gamma |-- [x:=v]t \in T }>.
Proof.
  dup.

  (* 旧证明：*)
  - intros Gamma x U t v T Ht Hv.
  generalize dependent Gamma. generalize dependent T.
  induction t; intros T Gamma H;
    inversion H; clear H; subst; simpl; eauto.
  admit. admit.

  (* 新证明：*)
  - introv Ht Hv. gen Gamma T.
  induction t; intros S Gamma H;
    inversion H; clear H; subst; simpl; eauto.
  admit. admit.
Abort.

End GenExample.

(* ================================================================= *)
(** ** 策略 [admits]、[admit_rewrite] 与 [admit_goal] *)

(** 临时承认某个子目标在构造证明时非常有用。
    这里提供若干策略，作为内建 [admit] 策略的实用包装。 *)

Module SkipExample.

(** 策略 [admits H: P] 把假设 [H: P] 加入语境，
    而不检查命题 [P] 是否为真。
    它便于利用一条事实并推迟其证明。
    注：[admits H: P] 只是 [assert (H:P). admit.] 的简写。 *)

Theorem demo_admits : True.
Proof.
  admits H: (forall n m : nat, (0 + n) * m = n * m).
Abort.

(** 策略 [admit_rewrite (E1 = E2)] 在目标中把 [E1] 替换为 [E2]，
    而不检查 [E1] 是否确实等于 [E2]。 *)

Theorem mult_plus_0 : forall n m : nat,
  (n + 0) * m = n * m.
Proof.
  dup 3.

  (* 旧证明：*)
  intros n m.
  assert (H: n + 0 = n). admit. rewrite -> H. clear H.
  reflexivity.

  (* 新证明：*)
  intros n m.
  admit_rewrite (n + 0 = n).
  reflexivity.

  (* 注：[admit_rewrite] 也可以像 [asserts_rewrite] 一样
     以引理陈述为参数。例如：*)
  intros n m.
  admit_rewrite (forall a, a + 0 = a).
  reflexivity.
Admitted.

(** 策略 [admit_goal] 把当前目标作为假设加入。
    这种作弊手法便于搭建归纳证明的结构，
    而无需担心归纳假设只施用于更小的实参。
    用 [skip_goal]，可以分两步构造证明：
    先检查主要论证能否走通，而不必花费时间修正归纳假设的细节；
    然后再专注于修正归纳假设的各个调用。 *)

Import Imp.
Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  (* 策略 [admit_goal] 创建一个名为 [IH] 的假设，
     断言 [ceval_deterministic] 的陈述为真。 *)
  admit_goal.
  (* 当然，若在这里调用 [assumption]，目标会被立刻解决；
     但重点是要真正完成证明，
     只在需要归纳假设的地方使用 [IH]。 *)
  introv E1 E2. gen st2.
  induction E1; introv E2; inverts E2 as.
  - (* E_Skip *) reflexivity.
  - (* E_Asgn *)
    subst n.
    reflexivity.
  - (* E_Seq *)
    intros st3 Red1 Red2.
    assert (st' = st3) as EQ1.
    { (* 断言的证明 *)
      (* 原为：[apply IHE1_1; assumption.] *)
      (* 现在：*) eapply IH. eapply E1_1. eapply Red1. }
    subst st3.
    (* 原为：[apply IHE1_2. assumption.] *)
    (* 现在：*) eapply IH. eapply E1_2. eapply Red2.
  (* 其余情形类似。 *)
Abort.

End SkipExample.

(* ================================================================= *)
(** ** 策略 [sort] *)

Module SortExamples.
  Import Imp.
(** 策略 [sort] 重排证明语境：
    把所有变量放到顶部，把所有假设放到底部，
    从而使证明语境更易读。 *)

Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2.
  induction E1; intros st2 E2; inverts E2.
  admit. admit. (* 略过一些平凡情形 *)
  sort. (* 观察语境如何被重排 *)
Abort.

End SortExamples.

(* ################################################################# *)
(** * 高级引理实例化的策略 *)

(** 最后一节描述一种【实例化|Instantiation】引理的机制：
    提供它的部分实参，其余实参保持隐式。
    未提供实例化的变量会变成【存在性变量|Existential Variable】，
    未提供实例化的事实会变成子目标。

    注：这一实例化机制远超「隐式参数」机制的能力。
    本节所述实例化机制的意义在于，
    你不再需要花时间琢磨该写多少个下划线符号。 *)

(** 本节将用到 Rocq 中分解合取与存在量化的一个有用特性。
    简言之，[intros] 或 [destruct] 这类策略可以接受模式
    [(H1 & H2 & H3 & H4 & H5)]，
    它是 [ [H1 [H2 [H3 [H4 H5] ] ] ] ] 的简写。
    例如，[destruct (H _ _ _ Htypt) as [T [Hctx Hsub]].]
    可以改写为 [destruct (H _ _ _ Htypt) as (T & Hctx & Hsub).]
    这种形式。 *)

(* ================================================================= *)
(** ** [lets] 的工作原理 *)

(** 当我们有一条想利用的引理（或假设）时，
    常常需要显式地给它提供实参。例如：
    [destruct (typing_inversion_var _ _ _ Htypt) as (T & Hctx & Hsub).]
    反复写出「下划线」符号很麻烦。
    我们不仅要弄清该写几个下划线，
    写出来的证明脚本还相当难看。用策略 [lets]，只需写：
    [lets (T & Hctx & Hsub): typing_inversion_var Htypt.]

    简言之，策略 [lets] 允许把引理特化到一堆变量与假设上。
    语法是 [lets I: E0 E1 .. EN]，
    即通过把事实 [E0] 应用到实参 [E1] 至 [EN]，
    构建名为 [I] 的假设。
    并非所有实参都需要提供，
    不过所提供的实参必须按正确顺序给出。
    该策略依赖基于类型的首匹配算法，
    以弄清如何用所给实参实例化该引理。 *)

Module ExamplesLets.

(* 为说明 [lets] 的工作原理，假设我们想利用下面这条引理。 *)

Import Maps.
Import Sub.STLCSub.
Import String.

Axiom typing_inversion_var : forall Gamma (x:string) T,
  <{ Gamma |-- x \in T }> ->
  exists S,
    Gamma x = Some S /\ S <: T.

(** 首先，假设我们有类型形如 [has_type G (var x) T] 的假设 [H]。
    我们可以通过调用策略 [lets K: typing_inversion_var H]
    获得引理 [typing_inversion_var] 的结论，如下所示。 *)

Lemma demo_lets_1 : forall (G:context) (x:string) (T:ty),
  <{ G |-- x \in T }> ->
  True.
Proof.
  intros G x T H. dup.

  (* 逐步：*)
  lets K: typing_inversion_var H.
  destruct K as (S & Eq & Sub).
  admit.

  (* 一步到位：*)
  lets (S & Eq & Sub): typing_inversion_var H.
  admit.
Abort.

(** 假定现在我们知道 [G]、[x] 与 [T] 的值，想获得 [S]，
    并让 [has_type G (var x) T] 作为子目标产生。
    为了指明我们希望 [typing_inversion_var] 的所有其余实参
    都作为子目标产生，我们使用三下划线符号 [___]。
    （后面我们会引入一个叫 [forwards] 的简写策略，
    以避免写三个下划线。） *)

Lemma demo_lets_2 : forall (G:context) (x:string) (T:ty), True.
Proof.
  intros G x T.
  lets (S & Eq & Sub): typing_inversion_var G x T ___.
Abort.

(** 通常，能用于证明 [has_type G (tm_var x) T] 的
    语境 [G] 与类型 [T] 各只有一个。
    所以不必显式给出 [G] 与 [T]。
    只需调用 [lets (S & Eq & Sub): typing_inversion_var x] 即可。
    变量 [G] 与 [T] 随后用存在性变量来实例化。 *)

Lemma demo_lets_3 : forall (x:string), True.
Proof.
  intros x.
  lets (S & Eq & Sub): typing_inversion_var x ___.
Abort.

(** 我们甚至可以不给任何实参来实例化 [typing_inversion_var]。
    此时会引入三个【归一|Unification】变量。 *)

Lemma demo_lets_4 : True.
Proof.
  lets (S & Eq & Sub): typing_inversion_var ___.
Abort.

(** 注：若 [lets] 只以引理名为参数，
    它只是把该引理加入证明语境，而不尝试实例化它的任何实参。 *)

Lemma demo_lets_5 : True.
Proof.
  lets H: typing_inversion_var.
Abort.

(** [lets] 最后一个有用特性是双下划线符号，
    它允许在多个实参类型相同时跳过某个实参。
    在下面的示例中，我们的假设对两个变量 [n] 与 [m] 量化，
    它们的类型都是 [nat]。我们想把 [m] 实例化为值 [3]，
    却不指定 [n] 的值。这可以通过写 [lets K: H __ 3] 来实现。 *)

Lemma demo_lets_underscore :
  (forall n m, n <= m -> n < m+1) ->
  True.
Proof.
  intros H.

  (* 若不使用双下划线，第一个实参（即 [n]）会被实例化为 3。 *)
  lets K: H 3. (* 得到类型为 [forall m, 3 <= m -> 3 < m+1] 的 [K] *)
    clear K.

  (* [3] 前面的双下划线表示我们要跳过一个类型为 [nat] 的值
     （因为 [3] 的类型是 [nat]）。于是变量 [m] 被实例化为 [3]。 *)
  lets K: H __ 3. (* 得到类型为 [?X <= 3 -> ?X < 3+1] 的 [K] *)
    clear K.
Abort.

(** 注：可以写 [lets: E0 E1 E2] 代替 [lets H: E0 E1 E2]，
    此时名字 [H] 是任意选取的。

    注：策略 [lets] 最多接受五个实参。
    若要提供超过五个，可用另一种语法：
    特殊符号 [>>] 引入的列表，
    例如 [lets H: (>> E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 10)]。 *)

End ExamplesLets.

(* ================================================================= *)
(** ** [applys]、[forwards] 与 [specializes] 的工作原理 *)

(** 策略 [applys]、[forwards] 与 [specializes] 是简写，
    可以代替 [lets] 执行特定任务。

    - [forwards] 是实例化引理全部实参的简写。
      更准确地说，[forwards H: E0 E1 E2 E3]
      等同于 [lets H: E0 E1 E2 E3 ___]，
      其中三下划线的含义与上文相同。

    - [applys] 借助 [lets] 的高级实例化模式构建一条引理，
      然后立刻应用它。于是，[applys E0 E1 E2 E3] 等同于
      先 [lets H: E0 E1 E2 E3]，再 [eapply H]，最后 [clear H]。

    - [specializes] 是用特定实参就地实例化
      语境中某条假设的简写。
      更准确地说，[specializes H E0 E1] 等同于
      先 [lets H': H E0 E1]，再 [clear H] 与 [rename H' into H]。

    [applys] 的使用示例见后文。[forwards] 的若干使用示例
    见教程章节 [UseAuto]。 *)
(* ################################################################# *)
(** * 小结 *)

(** 本章介绍了一批策略，它们让证明脚本更简洁，
    在改动之下也更稳健。

    - [introv] 与 [inverts] 改进了命名与反演。

    - [false] 与 [tryfalse] 有助于丢弃荒谬的目标。

    - [unfolds] 自动对头部定义调用 [unfold]。

    - [gen] 有助于为归纳设置目标。

    - [splits] 与 [branch]，用于处理 n 元结构。

    - [asserts_rewrite]、[cuts_rewrite] 与 [fequals]
      有助于处理等式。

    - [lets]、[forwards]、[specializes] 与 [applys]
      提供了极其便利的引理实例化手段。

    - [applys_eq] 省去了在应用引理之前手动改写的步骤。

    - [admits]、[admit_rewrite] 与 [admit_goal] 提供了灵活性，
      可以选择先尝试消除哪些子目标。

    善用这些策略能提升你在 Rocq 证明中的效率。

    若你想在自己的开发中使用 [LibTactics.v]，
    请务必从下列地址获取最新版本：
    {https://www.chargueraud.org/softs/tlc/}. *)

(* 2026-11-26 15:07 *)
