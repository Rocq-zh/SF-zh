(** * ImpCEvalFun: Imp 的求值函数 *)

(** 在 [Imp] 一章中我们看到，若用朴素的方式为 Imp 定义表示求值的
    函数，就会陷入困境。当时我们采用的方案，是把求值从函数式定义改为
    关系式定义。本可选章节考察的是：怎样让函数式的方法也能奏效。 *)

(* ################################################################# *)
(** * 一个有缺陷的求值器 *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
From Stdlib Require Import PeanoNat.
Import Nat.
From Stdlib Require Import EqNat.
From LF Require Import Imp Maps.
Local Open Scope com_scope.

(** 这是我们第一次尝试为命令编写求值函数，其中省略了 [while]。 *)

Fixpoint ceval_step1 (st : state) (c : com) : state :=
  match c with
    | <{ skip }> =>
        st
    | <{ l := a1 }> =>
        (l !-> aeval st a1 ; st)
    | <{ c1 ; c2 }> =>
        let st' := ceval_step1 st c1 in
        ceval_step1 st' c2
    | <{ if b then c1 else c2 end }> =>
        if (beval st b)
          then ceval_step1 st c1
          else ceval_step1 st c2
    | <{ while b1 do c1 end }> =>
        st  (* 假的 *)
  end.

(** 正如我们在 [Imp] 一章中指出的：在 ML 或 Haskell 这类传统的
    函数式语言中，while 情形可以这样写：

    | while b1 do c1 end =>
        if (beval st b1) then
          ceval_step1 st <{ c1; while b1 do c1 end }>
        else st

    Rocq 不接受这样的定义（[Error: Cannot guess
    decreasing argument of fix]），因为我们想定义的函数并不保证终止。
    的确，改动后的 [ceval_step1] 函数若作用于 [Imp.v] 中的 [loop] 程序，
    将永不终止。Rocq 不只是函数式编程语言，也是一致的逻辑，
    因此任何可能不终止的函数都必须被拒绝。下面这个无效(!)的
    Rocq 程序展示了：若 Rocq 允许不终止的递归函数，会出什么问题：

     Fixpoint loop_false (n : nat) : False := loop_false n.

    也就是说，像 [False] 这样的命题会变得可证（例如 [loop_false 0]
    会成为 [False] 的一个证明），这对 Rocq 的逻辑一致性将是一场灾难。

    因此，由于它并非在所有输入上都终止，[ceval_step1] 的完整版本
    无法在 Rocq 中写出，至少还得再加一个技巧才行…… *)

(* ################################################################# *)
(** * 一个计步的求值器 *)

(** 我们需要一个技巧：给求值函数传入一个【附加|Additional】参数，
    告诉它该运行多久。非正式地说，我们让求值器带着油箱里一定量的
    「汽油」启动，允许它一直运行，直到它要么按通常方式【终止】，
    要么耗尽汽油；此时我们干脆停止求值，说最终结果是空内存。
    （我们也可以说，结果是耗尽汽油那一刻的当前状态。这无关紧要，
    因为无论哪种情况，结果都是错的！） *)

Fixpoint ceval_step2 (st : state) (c : com) (i : nat) : state :=
  match i with
  | O => empty_st
  | S i' =>
    match c with
      | <{ skip }> =>
          st
      | <{ l := a1 }> =>
          (l !-> aeval st a1 ; st)
      | <{ c1 ; c2 }> =>
          let st' := ceval_step2 st c1 i' in
          ceval_step2 st' c2 i'
      | <{ if b then c1 else c2 end }> =>
          if (beval st b)
            then ceval_step2 st c1 i'
            else ceval_step2 st c2 i'
      | <{ while b1 do c1 end }> =>
          if (beval st b1)
          then let st' := ceval_step2 st c1 i' in
               ceval_step2 st' c i'
          else st
    end
  end.

(** 【注意】：人们很容易以为这里的索引 [i] 数的是「求值步数」。
    但仔细看就会发现并非如此：例如在【串连|Sequencing】规则中，
    同一个 [i] 会传给两个递归调用。弄清楚 [i] 究竟是如何处理的，
    对下面作为练习给出的 [ceval__ceval_step] 的证明很重要。

    这个求值器有一点不太好：从结果里看不出它是因程序正常终止而停下，
    还是因耗尽汽油而停下。下一版返回 [option state] 而非 [state]，
    以便区分正常终止与异常终止。 *)

Fixpoint ceval_step3 (st : state) (c : com) (i : nat)
                    : option state :=
  match i with
  | O => None
  | S i' =>
    match c with
      | <{ skip }> =>
          Some st
      | <{ l := a1 }> =>
          Some (l !-> aeval st a1 ; st)
      | <{ c1 ; c2 }> =>
          match (ceval_step3 st c1 i') with
          | Some st' => ceval_step3 st' c2 i'
          | None => None
          end
      | <{ if b then c1 else c2 end }> =>
          if (beval st b)
            then ceval_step3 st c1 i'
            else ceval_step3 st c2 i'
      | <{ while b1 do c1 end }> =>
          if (beval st b1)
          then match (ceval_step3 st c1 i') with
               | Some st' => ceval_step3 st' c i'
               | None => None
               end
          else Some st
    end
  end.

(** 我们可以引入一点辅助记法，把反复对可选状态做匹配的那些管道代码
    隐藏起来，从而提高这个版本的可读性。 *)

Notation "'LETOPT' x <== e1 'IN' e2"
   := (match e1 with
         | Some x => e2
         | None => None
       end)
   (right associativity, at level 60).

Fixpoint ceval_step (st : state) (c : com) (i : nat)
                    : option state :=
  match i with
  | O => None
  | S i' =>
    match c with
      | <{ skip }> =>
          Some st
      | <{ l := a1 }> =>
          Some (l !-> aeval st a1 ; st)
      | <{ c1 ; c2 }> =>
          LETOPT st' <== ceval_step st c1 i' IN
          ceval_step st' c2 i'
      | <{ if b then c1 else c2 end }> =>
          if (beval st b)
            then ceval_step st c1 i'
            else ceval_step st c2 i'
      | <{ while b1 do c1 end }> =>
          if (beval st b1)
          then LETOPT st' <== ceval_step st c1 i' IN
               ceval_step st' c i'
          else Some st
    end
  end.

Definition test_ceval (st:state) (c:com) :=
  match ceval_step st c 500 with
  | None    => None
  | Some st => Some (st X, st Y, st Z)
  end.

Example example_test_ceval :
     test_ceval empty_st

     <{ X := 2;
        if (X <= 1)
        then Y := 3
        else Z := 4
        end }>

     = Some (2, 0, 4).
Proof. reflexivity. Qed.

(** **** 练习： 1 star，标准，可选 (pup_to_n)

    编写一个 Imp 程序，把从 [1] 到 [X]（含两端，即 [1 + 2 + ... + X]）
    的数加起来存入变量 [Y]。确保你的解答能通过随后的测试。 *)

Definition pup_to_n : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example pup_to_n_1 :
  test_ceval (X !-> 5) pup_to_n
  = Some (0, 15, 0).
(* 在这里填写 *) Admitted.
(*
Proof. reflexivity. Qed.
*)
(** [] *)

(** **** 练习： 2 stars，标准，可选 (peven)

    编写一个 [Imp] 程序：若 [X] 为偶数则把 [Z] 置为 [0]，
    否则置为 [1]。用 [test_ceval] 测试你的程序。 *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 关系式求值与计步求值 *)

(** 与算术表达式和布尔表达式一样，我们期望求值的两种替代定义
    到头来其实是同一回事。本节说明确实如此。 *)

Theorem ceval_step__ceval: forall c st st',
      (exists i, ceval_step st c i = Some st') ->
      st =[ c ]=> st'.
Proof.
  intros c st st' H.
  inversion H as [i E].
  clear H.
  generalize dependent st'.
  generalize dependent st.
  generalize dependent c.
  induction i as [| i' ].

  - (* i = 0 -- contradictory *)
    intros c st st' H. discriminate H.

  - (* i = S i' *)
    intros c st st' H.
    destruct c;
           simpl in H; inversion H; subst; clear H.
      + (* skip *) apply E_Skip.
      + (* := *) apply E_Asgn. reflexivity.

      + (* ; *)
        destruct (ceval_step st c1 i') eqn:Heqr1.
        * (* Evaluation of r1 terminates normally *)
          apply E_Seq with s.
            apply IHi'. rewrite Heqr1. reflexivity.
            apply IHi'. assumption.
        * (* Otherwise -- contradiction *)
          discriminate H1.

      + (* if *)
        destruct (beval st b) eqn:Heqr.
        * (* r = true *)
          apply E_IfTrue. rewrite Heqr. reflexivity.
          apply IHi'. assumption.
        * (* r = false *)
          apply E_IfFalse. rewrite Heqr. reflexivity.
          apply IHi'. assumption.

      + (* while *) destruct (beval st b) eqn :Heqr.
        * (* r = true *)
         destruct (ceval_step st c i') eqn:Heqr1.
         { (* r1 = Some s *)
           apply E_WhileTrue with s. rewrite Heqr.
           reflexivity.
           apply IHi'. rewrite Heqr1. reflexivity.
           apply IHi'. assumption. }
         { (* r1 = None *) discriminate H1. }
        * (* r = false *)
          injection H1 as H2. rewrite <- H2.
          apply E_WhileFalse. apply Heqr. Qed.

(** **** 练习： 4 stars，高级 (ceval_step__ceval_inf)

    按通常的模板写出 [ceval_step__ceval] 的非形式化证明。
    （对归纳定义的值做分类讨论时，模板应当与归纳证明相同，
    只是没有归纳假设。）证明要把主要思想传达给人类读者，
    不要只是逐字转写形式化证明的步骤。 *)

(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_ceval_step__ceval_inf : option (nat*string) := None.
(** [] *)

Theorem ceval_step_more: forall i1 i2 st st' c,
  i1 <= i2 ->
  ceval_step st c i1 = Some st' ->
  ceval_step st c i2 = Some st'.
Proof.
induction i1 as [|i1']; intros i2 st st' c Hle Hceval.
  - (* i1 = 0 *)
    simpl in Hceval. discriminate Hceval.
  - (* i1 = S i1' *)
    destruct i2 as [|i2']. inversion Hle.
    assert (Hle': i1' <= i2') by lia.
    destruct c.
    + (* skip *)
      simpl in Hceval. inversion Hceval.
      reflexivity.
    + (* := *)
      simpl in Hceval. inversion Hceval.
      reflexivity.
    + (* ; *)
      simpl in Hceval. simpl.
      destruct (ceval_step st c1 i1') eqn:Heqst1'o.
      * (* st1'o = Some *)
        apply (IHi1' i2') in Heqst1'o; try assumption.
        rewrite Heqst1'o.
        apply (IHi1' i2') in Hceval; try assumption.
      * (* st1'o = None *)
        discriminate Hceval.

    + (* if *)
      simpl in Hceval. simpl.
      destruct (beval st b); apply (IHi1' i2') in Hceval;
        assumption.

    + (* while *)
      simpl in Hceval. simpl.
      destruct (beval st b); try assumption.
      destruct (ceval_step st c i1') eqn: Heqst1'o.
      * (* st1'o = Some *)
        apply (IHi1' i2') in Heqst1'o; try assumption.
        rewrite -> Heqst1'o.
        apply (IHi1' i2') in Hceval; try assumption.
      * (* i1'o = None *)
        discriminate Hceval.  Qed.

(** **** 练习： 3 stars，标准，特别有用 (ceval__ceval_step)

    请完成以下证明。你会在几处用到 [ceval_step_more]，
    以及关于 [<=] 和 [plus] 的一些基本事实。 *)

Theorem ceval__ceval_step: forall c st st',
      st =[ c ]=> st' ->
      exists i, ceval_step st c i = Some st'.
Proof.
  intros c st st' Hce.
  induction Hce.
  (* 在这里填写 *) Admitted.
(** [] *)

Theorem ceval_and_ceval_step_coincide: forall c st st',
      st =[ c ]=> st'
  <-> exists i, ceval_step st c i = Some st'.
Proof.
  intros c st st'.
  split. apply ceval__ceval_step. apply ceval_step__ceval.
Qed.

(* ################################################################# *)
(** * 再论求值的确定性 *)

(** 利用关系式定义与计步定义给出的求值相同这一事实，我们可以更漂亮地
    证明求值【关系】是【确定性|Determinism】的。 *)

Theorem ceval_deterministic' : forall c st st1 st2,
     st =[ c ]=> st1 ->
     st =[ c ]=> st2 ->
     st1 = st2.
Proof.
  intros c st st1 st2 He1 He2.
  apply ceval__ceval_step in He1.
  apply ceval__ceval_step in He2.
  inversion He1 as [i1 E1].
  inversion He2 as [i2 E2].
  apply ceval_step_more with (i2 := i1 + i2) in E1.
  apply ceval_step_more with (i2 := i1 + i2) in E2.
  rewrite E1 in E2. inversion E2. reflexivity.
  lia. lia.  Qed.

(* 2026-12-03 20:26 *)
