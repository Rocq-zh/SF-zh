(** * Auto: 更多自动化 *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From Stdlib Require Import Arith List.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.String.
From LF Require Import Maps.
From LF Require Import Imp.
Set Default Goal Selector "!".

(** 到目前为止，我们用到的还只是 Rocq 策略设施中手工的那部分。
    本章将更深入地了解 Rocq 若干强大的自动化特性：借助 [auto] 策略
    进行的【证明搜索|Proof Search】，借助 [Ltac] 假设匹配机制进行的
    自动【正向推理|Forward Reasoning】，以及用 [eapply] 与 [eauto]
    推迟【存在性变量|Existential Variable】的实例化。
    把这些特性与 Ltac 的脚本设施结合起来，能让某些证明短得惊人！
    用得恰当，它们还能让证明更易维护，也更能经受底层定义的改动。
    对 [auto] 与 [eauto] 更深入的讨论见《编程语言基础》中的
    [UseAuto] 一章。

    还有一大类自动化我们尚未多谈，即针对特定问题的内置
    【判定过程|Decision Procedure】：[lia] 是一例，本章末尾
    还会介绍另一种，名为 [congruence]。

    不过我们先从 [auto] 策略讲起。下面这个证明与 [Imp] 章中的
    证明几乎相同，只有几处小改动。我们将分几个阶段简化它。 *)

Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2;
  generalize dependent st2;
  induction E1; intros st2 E2; inversion E2; subst.
  - (* E_Skip *) reflexivity.
  - (* E_Asgn *) reflexivity.
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *.
    apply IHE1_2. assumption.
  (* E_IfTrue *)
  - (* b 求值为真 *)
    apply IHE1. assumption.
  - (* b 求值为假（矛盾） *)
    rewrite H in H5. discriminate.
  (* E_IfFalse *)
  - (* b 求值为真（矛盾） *)
    rewrite H in H5. discriminate.
  - (* b 求值为假 *)
    apply IHE1. assumption.
  (* E_WhileFalse *)
  - (* b 求值为假 *)
    reflexivity.
  - (* b 求值为真（矛盾） *)
    rewrite H in H2. discriminate.
  (* E_WhileTrue *)
  - (* b 求值为假（矛盾） *)
    rewrite H in H4. discriminate.
  - (* b 求值为真 *)
    rewrite (IHE1_1 st'0 H3) in *.
    apply IHE1_2. assumption.  Qed.

(* ################################################################# *)
(** * [auto] 策略 *)

(** 到目前为止，我们的证明脚本大多是逆向推进的：按名字逐个
    把相关的假设或引理应用于目标。 *)

Example auto_example_1 : forall (P Q R: Prop),
  (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  intros P Q R HPQ HQR HP.
  apply HQR. apply HPQ. assumption.
Qed.

(** [auto] 策略试图把我们从这种苦差事中解放出来，
    它搜索一串最终能证明目标的应用： *)

Example auto_example_1' : forall (P Q R: Prop),
  (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  auto.
Qed.

(** 凡能由 [intros] 与 [apply] 的任意组合解决的目标，
    [auto] 策略都能解决。 *)

(** 使用 [auto] 总是「安全」的，所谓安全是指它永不失败，
    也绝不改变证明状态：要么完全解决当前目标，要么什么也不做。 *)

(** 下面是更大的示例，展示 [auto] 的威力： *)

Example auto_example_2 : forall P Q R S T U : Prop,
  (P -> Q) ->
  (P -> R) ->
  (T -> R) ->
  (S -> T -> U) ->
  ((P -> Q) -> (P -> S)) ->
  T ->
  P ->
  U.
Proof. auto. Qed.

(** 从直觉上看，[auto] 策略可以理解为递归执行下列逆向搜索步骤：

    - 若 [assumption] 能关闭目标，就完成了。

    - 若目标是蕴含（[->]）或全称量词（[forall]），
      调用 [intro]（[intros] 的一元版本），对新目标继续。

    - 否则，应用一个结论能与目标统一的假设，再对新的子目标递归。
      若某个子目标关不掉，就回溯，改试其他与目标统一的假设。

    若没有候选路径能给出完整证明，[auto] 什么都不做，
    目标保持不变。 *)

(** 若 [auto] 没有像预期那样解决目标，可以用 [debug auto]
    查看追踪信息。事实上，即便 [auto] 【成功】，[debug auto]
    也会打印完整的搜索追踪，所以也能用它观察 [auto] 如何回溯： *)

Example auto_algorithm : forall (P Q R: Prop),
  (Q -> R) -> (* HQR : requires [Q] -- dead end *)
  ((P -> P) -> R) -> (* HPPR : requires [P -> P] -- proved by [intro]
                                                    and [assumption] *)
  R.
Proof. intros P Q R HQR HPPR. debug auto. Qed.

(** 原则上，证明搜索可能耗时任意久，因此 [auto] 的搜索深度
    有上限（默认为 5）。 *)

Example auto_example_3 : forall (P Q R S T U: Prop),
  (P -> Q) ->
  (Q -> R) ->
  (R -> S) ->
  (S -> T) ->
  (T -> U) ->
  P ->
  U.
Proof.
  intros P Q R S T U HPQ HQR HRS HST HTU HP.
  (* 对这个目标，[auto] 什么也不做，即便它看起来可以解决 *)
  auto.

  (* 我们加上 [debug] 关键字，看看在默认搜索深度 5 下
     [auto] 会做什么： *)
  debug auto.

  (* 它做了这些： *)
  (* apply HTU. *)
  (* apply HST. *)
  (* apply HRS. *)
  (* apply HQR. *)
  (* apply HPQ. *)
  (* 但接下来它无法证明 [P]，
     尽管 [P] 就在假设中 *)

  (* [auto] 还接受一个可选参数来改变最大搜索深度；
      本例中深度 6 就足够了： *)
  auto 6.
Qed.

(** 在搜索当前目标的可能证明时，[auto] 会同时考虑当前
    语境中的假设，以及一个包含其他引理与构造子的
    【提示数据库|Hint Database】。关于相等与逻辑运算符的
    一些常见引理，默认已加入这个数据库。 *)

Example auto_example_4 : forall P Q R : Prop,
  Q ->
  (Q -> R) ->
  P \/ (Q /\ R).
Proof. auto. Qed.

(** 若想看 [auto] 用了哪些事实，可改用 [info_auto]。
    与 [debug auto] 还会打印失败路径不同，[info_auto] 只显示
    成功的证明路径。 *)

Example auto_example_4' : forall P Q R : Prop,
  Q ->
  (Q -> R) ->
  P \/ (Q /\ R).
Proof.
  info_auto.
Qed.

(** [auto] 使用默认提示数据库中的以下事实： *)
Check or_intror : forall A B : Prop, B -> A \/ B.
Check conj : forall A B : Prop, A -> B -> A /\ B.

Example auto_example_5: 2 = 2.
Proof.
  info_auto.
Qed.

(** [auto] 涵盖了自反性，因为 [eq_refl] 正是默认提示数据库中的一条事实： *)
Check @eq_refl : forall A (x:A), x = x.

(** 我们可以只在某一次 [auto] 调用期间扩展提示数据库，
    写法是「[auto using ...]」。 *)

Lemma le_antisym : forall n m: nat, (n <= m /\ m <= n) -> n = m.
Proof. lia. Qed.

Example auto_example_6 : forall n m p q : nat,
  (p = q -> (n <= m /\ m <= n)) ->
  p = q ->
  n = m.
Proof.
  auto using le_antisym.
Qed.

(** 当然，任何一次开发中，都会有某些构造子与引理在证明里
    用得特别多。我们可以把它们加入全局提示数据库，做法是在
    顶层写

      Hint Resolve T : core.

    其中 [T] 是顶层定理，或某个归纳定义命题的构造子（即任何
    类型为蕴含式的对象）。作为简写，也可以写

      Hint Constructors c : core.

    让 Rocq 对 [c] 归纳定义中的【所有】构造子都执行一次
    [Hint Resolve]。

    有时还需要加入

      Hint Unfold d : core.

    其中 [d] 是已定义符号，好让 [auto] 懂得展开 [d] 的出现，
    从而多出一些应用它所知引理的机会。 *)

(** 除 [core] 之外，还可以定义专用的提示数据库，只在需要时
    激活；事实上，自建提示数据库而不去污染 [core]，才是好的风格。

    细节见 Rocq 参考手册。 *)

Hint Resolve le_antisym : core.

Example auto_example_6' : forall n m p q : nat,
  (p = q -> (n <= m /\ m <= n)) ->
  p = q ->
  n = m.
Proof.
  auto. (* 从数据库中取用提示 *)
Qed.

Definition is_fortytwo x := (x = 42).

Example auto_example_7: forall x,
  (x <= 42 /\ 42 <= x) -> is_fortytwo x.
Proof.
  auto.  (* 什么也不做 *)
Abort.

Hint Unfold is_fortytwo : core.

Example auto_example_7' : forall x,
  (x <= 42 /\ 42 <= x) -> is_fortytwo x.
Proof.
  auto. (* 也可试：info_auto。 *)
Qed.

(** 注意，示例上方的 [Hint Unfold is_fortytwo] 命令
    是必需的，因为与普通的 [apply] 策略不同，[auto] 执行的
    [simple apply] 步骤不做任何自动展开。 *)

(** 下面用 [auto] 对 [ceval_deterministic] 的证明脚本做第一轮简化。 *)

Theorem ceval_deterministic': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2.
  induction E1; intros st2 E2;
    inversion E2; subst; (* <- ends with ; *)
    auto.             (* <---- 这里正适合试用 auto *)
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *.
    auto.             (* <---- 还有一处 *)
  - (* E_IfTrue *)
    rewrite H in H5. discriminate.
  - (* E_IfFalse *)
    rewrite H in H5. discriminate.
  - (* E_WhileFalse *)
    rewrite H in H2. discriminate.
  - (* E_WhileTrue，b 为假 *)
    rewrite H in H4. discriminate.
  - (* E_WhileTrue，b 为真 *)
    rewrite (IHE1_1 st'0 H3) in *.
    auto.             (* <---- 以及另一处 *)
Qed.

(** 若一个证明中要反复使用某个策略，可以用 [Proof] 命令的变体，
    让该策略成为本证明内的默认策略。写成 [Proof with t]（[t] 为
    任意策略）之后，证明中的 [t1...] 就是 [t1;t] 的简写。
    作为示例，下面是前一证明的另一个版本，使用了 [Proof with auto]。 *)

Theorem ceval_deterministic'_alt: forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof with auto.
  intros c st st1 st2 E1 E2.
  generalize dependent st2.
  induction E1; intros st2 E2;
    inversion E2; subst...
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *...
  - (* E_IfTrue *)
    rewrite H in H5. discriminate.
  - (* E_IfFalse *)
    rewrite H in H5. discriminate.
  - (* E_WhileFalse *)
    rewrite H in H2. discriminate.
  - (* E_WhileTrue，b 为假 *)
    rewrite H in H4. discriminate.
  - (* E_WhileTrue，b 为真 *)
    rewrite (IHE1_1 st'0 H3) in *...
Qed.

(* ================================================================= *)
(** ** 练习 *)

From LF Require IndProp.

Module Exercises.

Import IndProp. Import Pumping.

(** **** 练习： 1 star，标准 (pumping_constant_ge_1_redux)

    用 [auto]、[lia] 和 [;]，只用「一行」重新证明这个引理。
    [IndProp] 中的「官方」证明大约要十几行。 *)

Lemma pumping_constant_ge_1 :
  forall T (re : reg_exp T),
    pumping_constant re >= 1.
(* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_pumping_constant_ge_1_redux : option (nat*string) := None.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 正则表达式优化练习 *)

(** **** 练习： 3 stars，标准 (re_opt_match_auto) *)

(** 为了简单说明自动化能带来什么好处，考虑[IndProp]中
    形式化的另一个正则表达式问题。同一个字符串集合可以由
    许多不同的正则表达式表示。例如 [App EmptyString re] 恰好
    匹配与 [re] 相同的字符串。我们可以写一个函数，在整个
    正则表达式中应用这一事实，从而把任意正则表达式「优化」成
    可能更简单的形式。（为简单起见，该函数不优化那些作为其他
    优化结果而出现的表达式。） *)

Fixpoint re_opt {T:Type} (re: reg_exp T) : reg_exp T :=
  match re with
  | App _ EmptySet => EmptySet
  | App EmptyStr re2 => re_opt re2
  | App re1 EmptyStr => re_opt re1
  | App re1 re2 => App (re_opt re1) (re_opt re2)
  | Union EmptySet re2 => re_opt re2
  | Union re1 EmptySet => re_opt re1
  | Union re1 re2 => Union (re_opt re1) (re_opt re2)
  | Star EmptySet => EmptyStr
  | Star EmptyStr => EmptyStr
  | Star re => Star (re_opt re)
  | EmptySet => EmptySet
  | EmptyStr => EmptyStr
  | Char x => Char x
  end.

(** 我们要证明正则表达式与其「优化」形式等价。
    下面是其正确性（一个方向）的手工证明，极其繁琐： *)

Lemma re_opt_match : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt re.
Proof.
  intros T re s M.
  induction M
    as [| x'
       | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
       | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
       | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2].
  - (* MEmpty *) simpl. apply MEmpty.
  - (* MChar *) simpl. apply MChar.
  - (* MApp *) simpl.
    destruct re1.
    + inversion IH1.
    + inversion IH1. simpl. destruct re2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r.  apply IH1.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
      * apply MApp.
        -- apply IH1.
        -- apply IH2.
  - (* MUnionL *) simpl.
    destruct re1.
    + inversion IH.
    + destruct re2.
      * apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
      * apply MUnionL. apply IH.
  - (* MUnionR *) simpl.
    destruct re1.
    + apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
      * apply MUnionR. apply IH.
 - (* MStar0 *) simpl.
    destruct re.
    + apply MEmpty.
    + apply MEmpty.
    + apply MStar0.
    + apply MStar0.
    + apply MStar0.
    + simpl.
      destruct re.
      * apply MStar0.
      * apply MStar0.
      * apply MStar0.
      * apply MStar0.
      * apply MStar0.
      * apply MStar0.
 - (* MStarApp *) simpl.
   destruct re.
   + inversion IH1.
   + inversion IH1. inversion IH2. apply MEmpty.
   + apply star_app.
     * apply MStar1. apply IH1.
     * apply IH2.
   + apply star_app.
     * apply MStar1.  apply IH1.
     * apply IH2.
   + apply star_app.
     * apply MStar1.  apply IH1.
     * apply IH2.
   + apply star_app.
     * apply MStar1.  apply IH1.
     * apply IH2.
Qed.

(** 用 [auto] 缩短该证明。上面的证明约有 200 行。
    请把它减到 50 行以内，且行密度与原证明相当。去掉所有
    [apply]，这样就不必再点名正则表达式特有的构造子与引理。

    提示：可以用自底向上的方法。先把下面整个证明复制粘贴过来，
    然后先自动化最内层的子弹点，再逐步向外推进。要经常检查
    整个证明是否仍能编译。若不能编译，就撤销最近的改动，
    直到回到一个能编译的证明。 *)

Lemma re_opt_match'' : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt re.
Proof.
(* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_re_opt_match'' : option (nat*string) := None.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 抽泵练习（可选） *)

(** **** 练习： 3 stars，高级，可选 (pumping_redux_strong)

    [IndProp] 中有一道更强的抽泵引理可选练习，请用
    [auto]、[lia]、[repeat]、[;]、[try] 等缩短其「官方」证明。 *)

Lemma pumping : forall T (re : reg_exp T) s,
    s =~ re ->
    pumping_constant re <= length s ->
    exists s1 s2 s3,
      s = s1 ++ s2 ++ s3 /\
        s2 <> [] /\
        length s1 + length s2 <= pumping_constant re /\
        forall m, s1 ++ napp m s2 ++ s3 =~ re.
Proof.
  (* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_pumping_redux_strong : option (nat*string) := None.
(** [] *)

End Exercises.

(* ################################################################# *)
(** * 搜索假设 *)

(** 证明变简单了，但仍有恼人的重复之处。先来处理矛盾情形。
    每种情形下，我们都有

      H1: beval st b = false

    与

      H2: beval st b = true

    这两个假设。矛盾一目了然，但要把它展示出来却有点麻烦：
    得先定位假设 [H1] 与 [H2]，再做一次 [rewrite]，接着做一次
    [discriminate]。我们想把这个过程自动化。

    （其实 Rocq 有一条内置策略 [congruence]，正好能处理这种情形。
    我们暂且不用它，以便演示如何手工构造正向搜索策略。）

    第一步：在 Ltac 中写一个小函数，把相关的那段脚本抽象出来。 *)

Ltac rwd H1 H2 := rewrite H1 in H2; discriminate.

Theorem ceval_deterministic'': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2;
  induction E1; intros st2 E2; inversion E2; subst; auto.
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *.
    auto.
  - (* E_IfTrue *)
    rwd H H5.                 (* <----- *)
  - (* E_IfFalse *)
    rwd H H5.                 (* <----- *)
  - (* E_WhileFalse *)
    rwd H H2.                 (* <----- *)
  - (* E_WhileTrue - b 为假 *)
    rwd H H4.                 (* <----- *)
  - (* EWhileTrue - b 为真 *)
    rewrite (IHE1_1 st'0 H3) in *.
    auto. Qed.

(** 这样好一些了，但我们更希望 Rocq 替我们找出相关的假设。
    这可以用 Ltac 的 [match goal] 设施做到。 *)

Ltac find_rwd :=
  match goal with
    H1: ?E = true, H2: ?E = false |- _
       =>
    rwd H1 H2
  end.

(** 这个 [match goal] 会寻找两个形如等式的不同假设：
    等号左侧是同一个任意表达式 [E]，右侧则是互相冲突的布尔值。
    若找到这样的假设，它就把 [H1] 与 [H2] 分别绑定为这两个
    假设的名字，并对它们应用 [rwd] 策略。

    在归纳的各个情形中把它加入所调用的策略，就能处理所有
    矛盾情形。 *)

Theorem ceval_deterministic''': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2;
  induction E1; intros st2 E2; inversion E2; subst;
       try find_rwd;                                  (* <------ *)
       auto.
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *.
    auto.
  - (* E_WhileTrue - b 为真 *)
    rewrite (IHE1_1 st'0 H3) in *.
    auto. Qed.

(** 再看剩下的情形。每种情形都要先给某个假设补上所需条件，
    再用它来做改写。我们可以把「找出该用哪些假设来改写」
    这项工作自动化。 *)

Ltac find_eqn :=
  match goal with
    H1: forall x, ?P x -> ?L = ?R,
    H2: ?P ?X
    |- _
    => rewrite (H1 X H2) in *
  end.

(** 模式 [forall x, ?P x -> ?L = ?R] 匹配任何形如
    「对所有 [x]，[x] 的某个性质蕴含某个等式」的假设。
    [x] 的这个性质绑定到模式变量 [P]，等式的左右两边分别
    绑定到 [L] 与 [R]，该假设的名字则绑定到 [H1]。接着模式
    [?P ?X] 匹配任何提供「[P] 对某个具体 [X] 成立」这一证据的
    假设。若两个模式都匹配成功，就在所有假设与目标上应用
    [rewrite]（用 [X] 实例化被量化的 [x]，并以 [H2] 作为
    [P X] 所需的证据）。 *)



Theorem ceval_deterministic'''': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2;
  induction E1; intros st2 E2; inversion E2; subst;
    try find_rwd;
    try find_eqn;    (* <------- *)
    auto.
Qed.

(** 这种做法最大的回报，是新证明脚本面对语言改动时更稳健。
    为了检验这一点，我们给语言添加一条 [REPEAT] 命令。 *)

Module Repeat.

Inductive com : Type :=
  | CSkip
  | CAsgn (x : string) (a : aexp)
  | CSeq (c1 c2 : com)
  | CIf (b : bexp) (c1 c2 : com)
  | CWhile (b : bexp) (c : com)
  | CRepeat (c : com) (b : bexp).

(** [REPEAT] 的行为类似 [while]，区别在于：循环守卫是在每次执行
    完循环体【之后】才检查的，而且只要守卫保持为【假】就继续循环。
    因此，循环体至少会执行一次。 *)

Notation "'repeat' x 'until' y 'end'" :=
         (CRepeat x y)
            (in custom com at level 0,
             x at level 99, y at level 99).
Notation "'skip'"  :=
         CSkip (in custom com at level 0).
Notation "x := y"  :=
         (CAsgn x y)
            (in custom com at level 0, x constr at level 0,
             y at level 85, no associativity).
Notation "x ; y" :=
         (CSeq x y)
           (in custom com at level 90, right associativity).
Notation "'if' x 'then' y 'else' z 'end'" :=
         (CIf x y z)
           (in custom com at level 89, x at level 99,
            y at level 99, z at level 99).
Notation "'while' x 'do' y 'end'" :=
         (CWhile x y)
            (in custom com at level 89, x at level 99, y at level 99).

Reserved Notation "st '=[' c ']=>' st'"
         (at level 40, c custom com at level 99, st' constr at next level).

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn  : forall st a1 n x,
      aeval st a1 = n ->
      st =[ x := a1 ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st  =[ c1 ]=> st'  ->
      st' =[ c2 ]=> st'' ->
      st  =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st  =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st  =[ while b do c end ]=> st''
  | E_RepeatEnd : forall st st' b c,
      st  =[ c ]=> st' ->
      beval st' b = true ->
      st  =[ repeat c until b end ]=> st'
  | E_RepeatLoop : forall st st' st'' b c,
      st  =[ c ]=> st' ->
      beval st' b = false ->
      st' =[ repeat c until b end ]=> st'' ->
      st  =[ repeat c until b end ]=> st''

  where "st =[ c ]=> st'" := (ceval c st st').

(** 我们头一次尝试这个确定性证明时并不太成功：
    先前的自动化没能处理 [E_RepeatEnd] 与 [E_RepeatLoop] 情形。 *)

Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2;
  induction E1;
    intros st2 E2; inversion E2; subst; try find_rwd; try find_eqn; auto.
  - (* E_RepeatEnd *)
    + (* b 求值为假（矛盾） *)
       find_rwd.
       (* 哎呀：[find_rwd] 为什么没能替我们解决？
          因为我们把步骤的顺序弄错了。 *)
  - (* E_RepeatLoop *)
     + (* b 求值为真（矛盾） *)
        find_rwd.
Qed.

(** 幸运的是，要修复它，只需交换 [find_eqn] 与 [find_rwd]
    的调用顺序。 *)

Theorem ceval_deterministic': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2;
  induction E1;
    intros st2 E2; inversion E2; subst; try find_eqn; try find_rwd; auto.
Qed.

End Repeat.

(** 这些示例只是让人领略 Rocq 中的「超级自动化」能走多远。
    [match goal] 的细节有点棘手（说实话，调试使用它的脚本并不
    怎么愉快）。但至少把一些简单用法用到证明里还是很值得：
    既能避免繁琐，也能让证明日后更经得起改动。 *)

(* ################################################################# *)
(** * [eapply] 与 [eauto] 策略 *)

(** 本章最后，再看 Rocq 的一项便利特性：推迟量词的
    实例化。为说明它的用处，先回忆[Imp]中的这个示例： *)

Example ceval_example1:
  empty_st =[
    X := 2;
    if (X <= 1)
      then Y := 3
      else Z := 4
    end
  ]=> (Z !-> 4 ; X !-> 2).
Proof.
  (* 我们给出中间状态 [st']…… *)
  apply E_Seq with (st' := X !-> 2).
  - apply E_Asgn. reflexivity.
  - apply E_IfFalse.
    + reflexivity.
    + apply E_Asgn. reflexivity.
Qed.


(** 证明的第一步必须显式给出一个相当长的表达式，
    帮 Rocq 实例化 [E_Seq] 构造子的一个「隐藏」参数。原因是
    [E_Seq] 的定义……

          E_Seq : forall c1 c2 st st' st'',
            st  =[ c1 ]=> st'  ->
            st' =[ c2 ]=> st'' ->
            st  =[ c1 ; c2 ]=> st''

   对不出现在其结论中的变量 [st'] 做了量化。因此，把结论与
   目标统一起来，并不能帮 Rocq 找到该变量的合适取值。若省略
   [with]，这一步就会失败（"Error: Unable to find an instance
   for the variable [st']"）。

   这个错误之所以荒唐，是因为 [st'] 的合适取值在紧接着的
   下一步（应用 [E_Asgn] 时）就变得一目了然。若 Rocq 能等到
   那一步，我们根本不必显式给出这个值。[eapply] 正是允许
   我们这样做： *)

Example ceval'_example1:
  empty_st =[
    X := 2;
    if (X <= 1)
      then Y := 3
      else Z := 4
    end
  ]=> (Z !-> 4 ; X !-> 2).
Proof.
  (* 1 *) eapply E_Seq. (* 引入存在性变量 [?st'] *)
  - (* 2 *) apply E_Asgn. (* 用 [X !-> ?n] 实例化 [?st']；
                       用一个全新的存在性变量 [?n] *)
    (* 3 *) simpl. reflexivity. (* 用 [2] 实例化 [?n] *)
  - (* 4 *) apply E_IfFalse.
    + reflexivity.
    + apply E_Asgn. reflexivity.
Qed.

(** [eapply H] 与 [apply H] 的行为相同，只有一点不同：
    把目标与 [H] 的结论统一之后，它不再检查统一过程中引入的
    变量在统一时是否都已得到具体取值。

    若逐步执行上面的证明，就会看到：位置 [1] 的目标在两个
    子目标中都提到【存在性变量】[?st']。下一步（位置 [2]）
    把 [?st'] 换成具体值。这个新值又含有新的存在性变量 [?n]，
    它接着由随后的 [reflexivity] 步（位置 [3]）实例化。开始
    处理第二个子目标（位置 [4]）时，我们会发现其中的 [?st']
    已换成它在第一个子目标中得到的取值。 *)

(** 我们迄今见过的若干策略，包括 [exists]、[constructor] 与 [auto]，
    都有类似 [eapply] 的变体。 *)

(** 例如，除 [exists] 外，Rocq 还提供 [eexists] 策略。
    为证明形如 [exists x, P x] 的目标，[exists t] 策略要求我们
    给出一个具体的项 [t]，把目标改成 [P t]。而 [eexists] 策略
    则改为引入一个全新的存在性变量 [?x]，留下目标 [P ?x]。
    [?x] 的值须在随后某个证明步骤中由统一确定。 *)

Example eexists_example : exists s',
  (Y !-> 1 ; X !-> 2) =[
    if (X <= Y)
      then Z := Y - X
      else Y := X + Z
    end
  ]=> s'.
Proof.
  eexists. eapply E_IfFalse.
  - reflexivity.
  - eapply E_Asgn. reflexivity.
Qed.

(** 类似地，[econstructor] 之于 [constructor]，犹如 [eapply]
    之于 [apply]。在 [ceval'_example1] 的证明中，本可以写
    [econstructor] 代替 [eapply E_Seq]：Rocq 会选出匹配的
    构造子（[E_Seq]），并把中间状态留作存在性变量，由后续
    步骤确定。下面是用 [econstructor] 再写一遍该证明。 *)

Example econstructor_example :
  empty_st =[
    X := 2;
    if (X <= 1)
      then Y := 3
      else Z := 4
    end
  ]=> (Z !-> 4 ; X !-> 2).
Proof.
  econstructor.
  - apply E_Asgn. reflexivity.
  - apply E_IfFalse.
    + reflexivity.
    + apply E_Asgn. reflexivity.
Qed.

(** [eauto] 策略与 [auto] 的工作方式相同，只是它用 [eapply] 而非
    [apply]。在示例中使用它之前，我们先给 [eauto] 一些提示，
    让它在证明搜索中使用 [ceval] 的构造子以及 [state] 与
    [total_map] 的定义。 *)

Hint Constructors ceval : core.
(* HIDE CH: I think better would be to choose another example that
   doesn't need `Hint Transparent` *)
Hint Transparent state total_map : core.

Example eauto_example : exists s',
  (Y !-> 1 ; X !-> 2) =[
    if (X <= Y)
      then Z := Y - X
      else Y := X + Z
    end
  ]=> s'.
Proof. info_eauto. Qed.

(** [info_eauto] 向我们展示 [eauto] 用了哪些事实。 *)

(** 专业提示：有人可能以为，既然 [eapply] 与 [eauto] 比
    [apply] 与 [auto] 更强，就该一直用它们。不幸的是，它们也
    明显更慢，尤其是 [eauto]。Rocq 专家多数时候仍用 [apply] 与
    [auto]，只在普通变体不够用时才切换到带 [e] 的变体。 *)

(* ################################################################# *)
(** * 对存在性变量的约束 *)

(** 为使 [Qed] 成功，所有存在性变量都须在证明结束时确定。
    否则 Rocq 会（正确地）拒绝接受该证明。记住：Rocq 策略构造
    证明对象，而含存在性变量的证明对象并不完整。 *)

Lemma silly1 : forall (P : nat -> nat -> Prop) (Q : nat -> Prop),
  (forall x y : nat, P x y) ->
  (forall x y : nat, P x y -> Q x) ->
  Q 42.
Proof.
  intros P Q HP HQ. eapply HQ. apply HP. Unshelve. exact 0.
(** [apply HP] 之后，Rocq 会给出警告："All the remaining goals are
    on the shelf"。意思是：所有顶层证明义务都已完成，但沿途有些
    目标被搁到一旁，留待以后处理，而我们并没有完成它们。试图
    用 [Qed] 结束证明会报错。（试试看！） *)
Abort.

(** 另一项约束是：存在性变量不能用含有普通变量的项来实例化，
    这些普通变量在该存在性变量创建时还不存在。（这一技术性
    限制的理由是：允许这种实例化会使 Rocq 的逻辑不一致。） *)

Lemma silly2 :
  forall (P : nat -> nat -> Prop) (Q : nat -> Prop),
  (exists y, P 42 y) ->
  (forall x y : nat, P x y -> Q x) ->
  Q 42.
Proof.
  intros P Q HP HQ. eapply HQ. destruct HP as [y HP'].
  Fail apply HP'.

(** 得到的错误（略去了一些细节）是：

      cannot instantiate "?y" because "y" is not in its scope

    这种情形有个简单的修法：在做 [eapply HQ] 【之前】先做
    [destruct HP]。 *)
Abort.

Lemma silly2_fixed :
  forall (P : nat -> nat -> Prop) (Q : nat -> Prop),
  (exists y, P 42 y) ->
  (forall x y : nat, P x y -> Q x) ->
  Q 42.
Proof.
  intros P Q HP HQ. destruct HP as [y HP'].
  eapply HQ. apply HP'.
Qed.

(** 最后一步的 [apply HP'] 把目标中的存在性变量与变量 [y]
    统一了起来。

    注意：[assumption] 在此情形下不起作用，因为它不能处理
    存在性变量。不过 Rocq 还提供 [eassumption]：只要某个前提
    能与目标匹配（匹配时允许对存在性变量做实例化），它就
    解决目标。若愿意，可以用它代替 [apply HP']。 *)

Lemma silly2_eassumption : forall (P : nat -> nat -> Prop) (Q : nat -> Prop),
  (exists y, P 42 y) ->
  (forall x y : nat, P x y -> Q x) ->
  Q 42.
Proof.
  intros P Q HP HQ. destruct HP as [y HP']. eapply HQ. eassumption.
Qed.

(** [eauto] 会使用 [eapply] 与 [eassumption]，
    从而进一步精简证明。 *)

Lemma silly2_eauto : forall (P : nat -> nat -> Prop) (Q : nat -> Prop),
  (exists y, P 42 y) ->
  (forall x y : nat, P x y -> Q x) ->
  Q 42.
Proof.
  intros P Q HP HQ. destruct HP as [y HP']. eauto.
Qed.

(* ################################################################# *)
(** * 相等求解器：[congruence] 策略 *)

(** Rocq 有若干专用策略，能依据针对特定数学或逻辑领域的
    算法，自动解决某类目标。其中 [lia] 已在 [Imp] 中介绍过，
    这里再学一个：[congruence]。 *)

(** [lia] 策略利用加法与乘法的事实来证明等式。
    处理这类公式还有一种更基本的办法：把其中出现的每个函数
    都当作黑箱，对其行为一无所知。仅凭相等本身的性质，仍可
    证明某些公式。例如，即便对 [f] 与 [g] 一无所知，也能证明
    [y = f x -> g y = g (f x)]： *)

Theorem eq_example1 :
  forall (A B C : Type) (f : A -> B) (g : B -> C) (x : A) (y : B),
    y = f x -> g y = g (f x).
Proof.
  intros. rewrite H. reflexivity.
Qed.

(** 相等的本质性质是：

    - 自反

    - 对称

    - 传递

    - 【合同|Congruence】：它与函数应用、谓词应用相容。 *)

(** 上面证明中 [rewrite] 所用的正是这一合同性质：
    若 [a = b]，则 [f a = f b]。（[ProofObjects] 一章以
    「莱布尼茨相等」之名进一步探讨了这一思想。） *)

(** [congruence] 策略是处理带未解释函数与其他符号的相等问题的
    判定过程。 *)

Theorem eq_example1' :
  forall (A B C : Type) (f : A -> B) (g : B -> C) (x : A) (y : B),
    y = f x -> g y = g (f x).
Proof.
  congruence.
Qed.

(** [congruence] 策略能处理构造子，甚至利用它们的单射性与互异性。 *)

Theorem eq_example2 : forall (n m o p : nat),
    (n, o) = (m, p) ->
    n = m.
Proof.
  congruence.
Qed.

Theorem eq_example3 : forall (X : Type) (h : X) (t : list X),
    nil <> h :: t.
Proof.
  congruence.
Qed.

(** 这给了我们另一种简化确定性证明的途径。即使不用定制策略，
    证明也能写得相当短： *)

Theorem ceval_deterministic_congruence: forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2.
  induction E1; intros st2 E2;
    inversion E2; subst;
    auto;
    try congruence. (* <---- 这解决了 4 种情形，原先要用
                             rewrite 与 discriminate 才能证明 *)
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *.
    auto.
  - (* E_WhileTrue, with b true *)
    rewrite (IHE1_1 st'0 H3) in *.
    auto.
Qed.

(** **** 练习： 2 stars，标准 (automatic_solvers)

    下列练习若用（相对）长的手工证明脚本也能证出，
    但每个都只需调用一次我们学过的自动求解器
    （[congruence] 或 [lia]）即可解决。 *)

Theorem cons_equal : forall {X} (n m: X) (l: list X),
    n = m -> n :: l = m :: l.
Proof. (* 在这里填写 *) Admitted.

Theorem plus_le_cancel_r : forall n m p : nat,
    n + p <= m + p -> n <= m.
Proof. (* 在这里填写 *) Admitted.

Theorem no_half : forall n,
    2 * n <> 1.
Proof. (* 在这里填写 *) Admitted.

Theorem pair_equal : forall {X} (a b c d: X) (e: X * X),
    (a, (b, c)) = (d, e) ->
    e = (d, c) ->
    b = d.
Proof. (* 在这里填写 *) Admitted.
(** [] *)


(* 2026-12-05 18:49 *)
