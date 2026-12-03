(** * AltAuto: 自动化的精简处理 *)

(** 到目前为止，我们做证明只用了 Rocq 的少数几种策略，
    完全无视它自动构造部分证明的强大设施。熟悉这些设施需要
    花些功夫（Rocq 的自动化是一件威力强大的工具），但它能让我们
    把精力扩展到更复杂的定义与更有趣的性质上，而不被枯燥、重复、
    低层的细节淹没。

    本章将学习

    - 泛策略，它允许把策略组合起来；

    - 让处理假设名不那么繁琐、也更易维护的新策略；

    - 无需人工协助即可证明有限几类定理的【自动求解器|Automatic Solver】；

    - 用 [auto] 策略做的【证明搜索|Proof Search】；以及

    - 用于编写策略的 [Ltac] 语言。

    这些特性能让证明短得惊人。用得恰当的话，它们还能让证明
    更易维护，也更能承受底层定义的改动。

    本章是[Imp]与[Auto]两章合起来的替代方案。那两章在
    编程语言元理论的语境下覆盖了大致相同的自动化材料。对 [auto]
    更深入的讲解，见《编程语言基础》中的[UseAuto]一章。 *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From Stdlib Require Import Arith List.
From LF Require Import IndProp.

(** 作为自动化优势的一个简单示例，我们来看[IndProp]中
    形式化过的正则表达式上的另一个问题。同一个字符串集合可由
    许多不同的正则表达式表示。例如 [App EmptyString re]
    恰好匹配与 [re] 相同的字符串。我们可以写一个函数，
    把这一事实贯穿于整个正则表达式，从而把任意正则表达式
    「优化」成可能更简单的形式。（为简单起见，该函数不优化
    作为其他优化结果出现的表达式。） *)

Fixpoint re_opt_e {T:Type} (re: reg_exp T) : reg_exp T :=
  match re with
  | App EmptyStr re2 => re_opt_e re2
  | App re1 re2 => App (re_opt_e re1) (re_opt_e re2)
  | Union re1 re2 => Union (re_opt_e re1) (re_opt_e re2)
  | Star re => Star (re_opt_e re)
  | _ => re
  end.

(** 我们希望证明正则表达式与其「优化」形式等价。
    该等价的一个方向如下（另一个方向类似）。 *)

Lemma re_opt_e_match : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt_e re.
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
    + apply MApp.
      * apply IH1.
      * apply IH2.
    + inversion Hmatch1. simpl. apply IH2.
    + apply MApp.
      * apply IH1.
      * apply IH2.
    + apply MApp.
      * apply IH1.
      * apply IH2.
    + apply MApp.
      * apply IH1.
      * apply IH2.
    + apply MApp.
      * apply IH1.
      * apply IH2.
  - (* MUnionL *) simpl. apply MUnionL. apply IH.
  - (* MUnionR *) simpl. apply MUnionR. apply IH.
  - (* MStar0 *) simpl. apply MStar0.
  - (* MStarApp *) simpl. apply MStarApp.
    * apply IH1.
    * apply IH2.
Qed.

(** 那个证明里的重复很烦人。若还想扩展优化函数、
    处理其他类似的改写机会，这就会成为真正的问题。
    我们可以用【泛策略】理顺这个证明，下一节就讲它。 *)

(* ################################################################# *)
(** * 泛策略 *)

(** 【泛策略|Tacticals】是以其他策略为参数的策略，
    也可以说是「高阶策略」。 *)

(* ================================================================= *)
(** ** [try] 泛策略 *)

(** 若 [T] 是策略，则 [try T] 与 [T] 几乎相同，只是当 [T] 失败时，
    [try T] 会【成功地】什么也不做，而非失败。 *)

Theorem silly1 : forall n, 1 + n = S n.
Proof. try reflexivity. (* 这就只是做了 [reflexivity] *) Qed.

Theorem silly2 : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  Fail reflexivity.
  try reflexivity. (* 证明状态未变 *)
  apply HP.
Qed.

(** 在这些完全手工的证明里，其实没有理由用 [try]，
    但与接下来要讲的 [;] 泛策略配合做自动化证明时，它非常有用。 *)

(* ================================================================= *)
(** ** 序列泛策略 [;]（简单形式） *)

(** 最常见的形式中，用分号 [;] 写的序列泛策略以两个策略为参数。
    复合策略 [T; T'] 先执行 [T]，再在 [T] 生成的【每个子目标】上
    执行 [T']。 *)

(** 例如，考虑下列平凡引理： *)

Lemma simple_semi : forall n, (n + 1 =? 0) = false.
Proof.
  intros n.
  destruct n eqn:E.
    (* 留下两个子目标，它们的处理方式相同…… *)
    - (* n=0 *) simpl. reflexivity.
    - (* n=Sn' *) simpl. reflexivity.
Qed.

(** 我们可以用 [;] 泛策略简化这个证明： *)

Lemma simple_semi' : forall n, (n + 1 =? 0) = false.
Proof.
  intros n.
  (* 对当前目标做 [destruct] *)
  destruct n;
  (* 然后对每个得到的子目标做 [simpl] *)
  simpl;
  (* 并对每个得到的子目标做 [reflexivity] *)
  reflexivity.
Qed.

(** 或者更简洁地，[destruct] 可以做 [intro]，而 [simpl] 可以省略： *)

Lemma simple_semi'' : forall n, (n + 1 =? 0) = false.
Proof.
  destruct n; reflexivity.
Qed.

(** **** 练习： 3 stars，标准 (try_sequence) *)

(** 请用 [try] 与 [;] 证明下列定理。像上面的 [simple_semi''] 一样，
    每个证明脚本都应是策略序列 [t1; ...; tn.]，且 [Proof.] 与
    [Qed.] 之间只有一个句点。我们称这种证明为「一击」证明。 *)

Theorem andb_eq_orb :
  forall (b c : bool),
  (andb b c = orb b c) ->
  b = c.
Proof. (* 在这里填写 *) Admitted.

Theorem add_assoc : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof. (* 在这里填写 *) Admitted.

Fixpoint nonzeros (lst : list nat) :=
  match lst with
  | [] => []
  | 0 :: t => nonzeros t
  | h :: t => h :: nonzeros t
  end.

Lemma nonzeros_app : forall lst1 lst2 : list nat,
  nonzeros (lst1 ++ lst2) = (nonzeros lst1) ++ (nonzeros lst2).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** 把 [try] 与 [;] 一起用，可以改进关于正则表达式优化的证明。 *)

Lemma re_opt_e_match' : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt_e re.
Proof.
  intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2];
    (* 在此对每种情况做 [simpl]： *)
    simpl.
  - (* MEmpty *) apply MEmpty.
  - (* MChar *) apply MChar.
  - (* MApp *)
    destruct re1;
    (* 多数情况都遵循同一套做法。注意 [apply MApp] 给出两个子目标：
       [try apply IH1] 在【两者】上运行，在第一个上成功而第二个上
       不成功；随后 [apply IH2] 在剩余目标上运行。 *)
    try (apply MApp; try apply IH1; apply IH2).
    (* 有意思的情形是 [re1 = EmptyStr]：此时 [try...] 不起作用，
       必须诉诸这一事实：[re1] 只匹配空串。 *)
    inversion Hmatch1. simpl. apply IH2.
  - (* MUnionL *) apply MUnionL. apply IH.
  - (* MUnionR *) apply MUnionR. apply IH.
  - (* MStar0 *) apply MStar0.
  - (* MStarApp *)  apply MStarApp. apply IH1.  apply IH2.
Qed.

(* ================================================================= *)
(** ** 序列泛策略 [;]（局部形式） *)

(** 序列泛策略 [;] 还有比上面简单的 [T; T'] 更一般的形式。
    若 [T]、[T1]、……、[Tn] 是策略，则

[[ T; [T1 | T2 | ... | Tn] ]]

    是这样的策略：先执行 [T]，再在 [T] 生成的第一个子目标上局部
    执行 [T1]，在第二个子目标上局部执行 [T2]，依此类推。因此
    [T; T'] 等价于在所有子目标上局部执行 [T']：

      T; [T' | T' | ... | T']

    例如，下面的证明清楚显示了哪些策略用来解基本情形，
    哪些用来解归纳情形。
 *)

Theorem app_length : forall (X : Type) (lst1 lst2 : list X),
    length (lst1 ++ lst2) = (length lst1) + (length lst2).
Proof.
  intros; induction lst1;
    [reflexivity | simpl; rewrite IHlst1; reflexivity].
Qed.

(** 恒等策略 [idtac] 总是成功，且不改变证明状态。我们可以用它
    把前一证明中的 [reflexivity] 提取出来。 *)

Theorem app_length' : forall (X : Type) (lst1 lst2 : list X),
    length (lst1 ++ lst2) = (length lst1) + (length lst2).
Proof.
  intros; induction lst1;
    [idtac | simpl; rewrite IHlst1];
    reflexivity.
Qed.

(** **** 练习： 1 star，标准 (notry_sequence) *)

(** 下列定理请用「一击」式证明，但这次不要用 [try]。 *)

Theorem add_assoc' : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** 我们可以用序列泛策略的局部形式，给出优化证明的一个略整洁的
    版本。有两行改动，如下用 [<===] 标出。 *)

Lemma re_opt_e_match'' : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt_e re.
Proof.
  intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2];
    (* 在此对每种情况做 [simpl]： *)
    simpl.
  - (* MEmpty *) apply MEmpty.
  - (* MChar *) apply MChar.
  - (* MApp *)
    destruct re1;
    try (apply MApp; [apply IH1 | apply IH2]).  (* <=== *)
    inversion Hmatch1. simpl. apply IH2.
  - (* MUnionL *) apply MUnionL. apply IH.
  - (* MUnionR *) apply MUnionR. apply IH.
  - (* MStar0 *) apply MStar0.
  - (* MStarApp *)  apply MStarApp; [apply IH1 | apply IH2].  (* <=== *)
Qed.

(** 局部形式也可在策略列表的中间使用 [..]：

[[ T; [T1 .. | Tn] ]]

    这样 [T1] 应用于第一个子目标，[Tn] 应用于最后一个子目标，
    [T1] 也应用于第一个与最后一个之间的所有子目标。 *)

(** 注意 [T1] 与 [..] 之间没有竖线。不过，竖线也可以补上：

[[ T; [T1 | .. | Tn] ]]

    此时第一个与最后一个之间的子目标上不应用任何策略。

    其他策略可以出现在列表中 [..] 的前面或后面，也可以省略：

    - [T; [T1 | T2 .. | Tn' | Tn]]
    - [T; [T1 ..]]
    - [T; [.. | Tn]]

    当然，列表中只能有一个 [..]，否则策略该重复多少次就不明确。 *)

(** 作为例子，下面是我们在[IndProp]中证明过的一个引理： *)

Lemma star_app': forall T (s1 s2 : list T) (re : reg_exp T),
  s1 =~ Star re ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.
Proof.
  intros T s1 s2 re H1.
  remember (Star re) as re' eqn:Eq.
  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2].
  - (* MEmpty *)  discriminate.
  - (* MChar *)   discriminate.
  - (* MApp *)    discriminate.
  - (* MUnionL *) discriminate.
  - (* MUnionR *) discriminate.
  - (* MStar0 *)  intros H. apply H.
  - (* MStarApp *)
    intros H1. rewrite <- app_assoc.
    apply MStarApp.
    + apply Hmatch1.
    + apply IH2.
      * apply Eq.
      * apply H1.
Qed.

(** 使用 [..]，我们可以把它缩减如下： *)

Lemma star_app'': forall T (s1 s2 : list T) (re : reg_exp T),
  s1 =~ Star re ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.
Proof.
  intros T s1 s2 re H1.
  remember (Star re) as re' eqn:Eq.
  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2];
    [discriminate .. | intros H; apply H | idtac]. (* <=== *)
  (* MStarApp *)
  intros H1. rewrite <- app_assoc.
  apply MStarApp.
  + apply Hmatch1.
  + apply IH2.
    * apply Eq.
    * apply H1.
Qed.

(* ================================================================= *)
(** ** [repeat] 泛策略 *)

(** [repeat] 泛策略接受另一个策略，并不断应用它，
    直到它失败或不再取得进展。下面是说明 [10] 位于一个
    长列表中的示例： *)

Theorem In10 : In 10 [1;2;3;4;5;6;7;8;9;10].
Proof.
  repeat (try (left; reflexivity); right).
Qed.

(** 策略 [repeat T] 永不失败：若 [T] 不能作用于原目标，
    [repeat] 仍成功且不改变原目标（即重复零次）。 *)

Theorem In10' : In 10 [1;2;3;4;5;6;7;8;9;10].
Proof.
  repeat (left; reflexivity).
  repeat (right; try (left; reflexivity)).
Qed.

(** 策略 [repeat T] 对 [T] 的应用次数没有上界。若 [T] 总会成功，
    [repeat T] 就会永远循环（例如 [repeat simpl] 会循环，
    因为 [simpl] 总会成功）。Rocq 项语言 Gallina 的求值保证终止，
    策略的求值则不保证。这不影响 Rocq 的逻辑一致性：[repeat]
    等策略只是引导 Rocq 构造证明。若构造过程发散，只说明我们
    没能构造出证明，而非构造了错误的证明。 *)

(** **** 练习： 1 star，标准 (ev100)

    证明 100 是偶数。你的证明脚本应相当短。 *)

Theorem ev100: ev 100.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 一个优化练习 *)
(** **** 练习： 4 stars，标准 (re_opt) *)

(** 考虑这个更强大的正则表达式优化器版本。 *)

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

(* 下面是其正确性（一个方向）的极其繁琐的手工证明： *)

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

(* 用到目前为止描述的泛策略缩短这个证明。上面的证明约 200 行。
   把它减到 50 行以内，密度与原证明相当。
   七个顶层子弹点各用一击证明解决。

   提示：采用自底向上的方法。先把下面整个证明复制下来。
   再先自动化最内层的子弹点，逐步向外推进。
   经常复查整个证明是否仍能编译。若不能，就撤销最近的改动，
   直到重新得到能编译的证明。 *)

Lemma re_opt_match' : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt re.
Proof.
(* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_re_opt : option (nat*string) := None.

(** [] *)

(* ################################################################# *)
(** * 免去提及名字的策略 *)

(** 到目前为止，我们都依赖知道假设的名字。例如，为证明
    下列简单定理，我们硬编码了名字 [HP]： *)

Theorem hyp_name : forall (P : Prop), P -> P.
Proof.
  intros P HP. apply HP.
Qed.

(** 我们费心为 [HP] 起了个名字，之后又必须记住它。
    若后来在某处改了名，就得处处改。同样，若给定理添加新参数，
    就得调整 [intros] 列表。这让维护大型证明变得困难。
    因此 Rocq 提供了若干策略，让证明脚本不必硬编码名字。 *)

(* ================================================================= *)
(** ** [assumption] 策略 *)

(** [assumption] 策略有助于理顺上面的证明。它逐一检查
    假设，若发现其中某个假设就是目标，就用它结束证明。 *)

Theorem no_hyp_name : forall (P : Prop), P -> P.
Proof.
  intros. assumption.
Qed.

(** 有人可能反驳说，假设名能改善证明脚本的自我文档化。
    有时或许如此。但对上面两个证明，第一个提到了不必要的细节，
    而第二个可简单转述为「结论由诸假设推出」。

    无论如何，与（好的）非形式化数学证明不同，Rocq 证明脚本
    通常对读者没有那么大的启发。担心假设名是否丰富、是否
    自我文档化，也许是多虑了。 *)

(* ================================================================= *)
(** ** [contradiction] 策略 *)

(** [contradiction] 策略处理一些特设的情形：某个假设含 [False]，
    或两个假设推出 [False]。 *)

Theorem false_assumed : False -> 0 = 1.
Proof.
  intros H. destruct H.
Qed.

Theorem false_assumed' : False -> 0 = 1.
Proof.
  intros. contradiction.
Qed.

Theorem contras : forall (P : Prop), P -> ~P -> 0 = 1.
Proof.
  intros P HP HNP. exfalso. apply HNP. apply HP.
Qed.

Theorem contras' : forall (P : Prop), P -> ~P -> 0 = 1.
Proof.
  intros. contradiction.
Qed.

(* ================================================================= *)
(** ** [subst] 策略 *)

(** [subst] 策略替换掉一个标识符：处处替换它，并从语境中
    消去它。这有助于我们在 [rewrite] 中不给假设命名。 *)

Theorem many_eq : forall (n m o p : nat),
  n = m ->
  o = p ->
  [n; o] = [m; p].
Proof.
  intros n m o p Hnm Hop. rewrite Hnm. rewrite Hop. reflexivity.
Qed.

Theorem many_eq' : forall (n m o p : nat),
  n = m ->
  o = p ->
  [n; o] = [m; p].
Proof.
  intros. subst. reflexivity.
Qed.

(** 实际上该策略有两种形式。

     - [subst x] 在语境中找假设 [x = e] 或 [e = x]，
       在语境与当前目标中处处把 [x] 换成 [e]，并从语境去掉该假设。

     - [subst] 替换掉【所有】形如 [x = e] 或 [e = x] 的假设。 *)

(* ================================================================= *)
(** ** [constructor] 策略 *)

(** [constructor] 策略试图找出一个构造子 [c]（来自当前环境中
    合适的 [Inductive] 定义），应用它来解决当前目标。 *)

Check ev_0 : ev 0.
Check ev_SS : forall n : nat, ev n -> ev (S (S n)).

Example constructor_example: forall (n:nat),
    ev (n + n).
Proof.
  induction n; simpl.
  - constructor. (* 应用 ev_0 *)
  - rewrite add_comm. simpl. constructor. (* 应用 ev_SS *)
    assumption.
Qed.

(** 警告：若有多个构造子可用，[constructor] 按 [Inductive]
    定义中的顺序选第一个。那可能不是你想要的。 *)

(* ################################################################# *)
(** * 自动求解器 *)

(** Rocq 有若干专用策略，能以完全自动化的方式解决某几类目标。
    这些策略基于为特定数学或逻辑领域中的验证而开发的精巧算法。

    有些自动求解器是【判定过程|Decision Procedure】，即总是终止、
    总给出正确答案的算法。在这里，这意味着它们总能找到正确的
    证明，或正确断定目标无效。另一些自动求解器则是
    【不完备|Incomplete】的：它们可能找不到合法目标的证明。 *)

(* ================================================================= *)
(** ** 线性整数算术：[lia] 策略 *)

(** [lia] 策略实现整数线性算术的判定过程，那是命题逻辑与
    算术的一个子集。它接受按如下方式构造的目标作为输入：

      - 类型为 [nat]、[Z] 等整数类型的变量与常量；

      - 算术运算符 [+]、[-]、[*] 与 [^]；

      - 相等 [=] 与序关系 [<]、[>]、[<=]、[>=]；以及

      - 逻辑联结词 [/\]、[\/]、[~]、[->]、[<->]，以及常量
        [True] 与 [False]。

    【线性】目标涉及形如 [c1 * x1 + ... + cn * xn] 的表达式上的
    （不）等式，其中 [ci] 是常量，[xi] 是变量。

    - 对线性目标，[lia] 要么解决目标，要么失败，而失败意味着
      目标确实无效。

    - 对非线性目标，[lia] 也总是要么解决、要么失败。但此时失败
      未必意味着目标无效，可能只是因非线性而超出了 [lia] 的能力。

    另外，[lia] 会按需做 [intros]。 *)

From Stdlib Require Import Lia.

Theorem lia_succeed1 : forall (n : nat),
  n > 0 -> n * 2 > n.
Proof. lia. Qed.

Theorem lia_succeed2 : forall (n m : nat),
    n * m = m * n.
Proof.
  lia. (* 虽非线性但可解 *)
Qed.

Theorem lia_fail1 : 0 = 1.
Proof.
  Fail lia. (* 目标无效 *)
Abort.

Theorem lia_fail2 : forall (n : nat),
    n >= 1 -> 2 ^ n = 2 * 2 ^ (n - 1).
Proof.
  Fail lia. (* 目标非线性、合法，但 lia 不可解 *)
Abort.

(** 还有别的策略能解算术目标。例如 [ring] 与 [field] 能解
    【环|Ring】与【域|Field】这两种代数结构上的方程，策略名
    即由此而来。这些策略不做 [intros]。 *)

From Stdlib Require Import Ring.

Theorem mult_comm : forall (n m : nat),
    n * m = m * n.
Proof.
  intros n m. ring.
Qed.

(* ================================================================= *)
(** ** 相等：[congruence] 策略 *)

(** [lia] 策略利用加法与乘法的事实来证明等式。处理这类
    公式还有一种更基本的思路：把其中出现的每个函数都当作黑盒，
    对它的行为一无所知。即便如此，仅凭相等本身的性质，仍能
    证明某些公式。例如 [y = f x -> g y = g (f x)]，哪怕我们对
    [f] 与 [g] 一无所知：
 *)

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

    - 【合同|Congruence】：它尊重函数与谓词应用。 *)

(** 上面证明中 [rewrite] 用的正是这一合同性质：
    若 [a = b]，则 [f a = f b]。（[ProofObjects]一章会以
    「莱布尼茨相等」之名进一步探讨这一思想。） *)

(** [congruence] 策略是带未解释函数与其他符号的相等的判定过程。 *)

Theorem eq_example1' :
  forall (A B C : Type) (f : A -> B) (g : B -> C) (x : A) (y : B),
    y = f x -> g y = g (f x).
Proof.
  congruence.
Qed.

(** [congruence] 策略能处理构造子，甚至利用它们的单射性
    与互异性。 *)

Theorem eq_example2 : forall (n m o p : nat),
    n = m ->
    o = p ->
    (n, o) = (m, p).
Proof.
  congruence.
Qed.

Theorem eq_example3 : forall (X : Type) (h : X) (t : list X),
    [] <> h :: t.
Proof.
  congruence.
Qed.

(* ================================================================= *)
(** ** 命题：[intuition] 策略 *)

(** 【重言式|Tautology】是总是可证的逻辑公式。若一个公式
    不使用量词，或至少证明时不必实例化量词，则称它是
    【命题式|Propositional】的。[intuition] 策略在 Rocq 的
    构造性（即直觉主义）逻辑中实现命题重言式的判定过程。
    即便目标不是命题重言式，[intuition] 也会试图把它归约为
    更简单的子目标。 *)

Theorem intuition_succeed1 : forall (P : Prop),
    P -> P.
Proof. intuition. Qed.

Theorem intuition_succeed2 : forall (P Q : Prop),
    ~ (P \/ Q) -> ~P /\ ~Q.
Proof. intuition. Qed.

Theorem intuition_simplify1 : forall (P : Prop),
    ~~P -> P.
Proof.
  intuition. (* 不是构造性合法的公式 *)
Abort.

Theorem intuition_simplify2 : forall (x y : nat) (P Q : nat -> Prop),
  x = y /\ (P x -> Q x) /\ P x -> Q y.
Proof.
  Fail congruence. (* 命题把它难住 *)
  intuition. (* [=] 把它难住，但它简化了命题 *)
  congruence.
Qed.

(** 在前例中，[congruence] 与 [intuition] 单用都解决不了
    目标。但 [intuition] 把目标中涉及的命题化简之后，[congruence]
    就能成功。针对这类情形，[intuition] 接受一个可选参数：
    一个作用于 [intuition] 生成的所有未解决目标的策略。借此
    可以给出更短的证明： *)

Theorem intuition_simplify2' : forall (x y : nat) (P Q : nat -> Prop),
  x = y /\ (P x -> Q x) /\ P x -> Q y.
Proof.
  intuition congruence.
Qed.

(* ================================================================= *)
(** ** 与自动求解器的练习 *)

(** **** 练习： 2 stars，标准 (automatic_solvers)

    下列练习摘自前面各章，在那里是用（相对）长的证明脚本证出的。
    现在每个都应只需调用一次自动求解器即可证明。 *)

Theorem plus_id_exercise_from_basics : forall n m o : nat,
  n = m -> m = o -> n + m = m + o.
Proof. (* 在这里填写 *) Admitted.

Theorem add_assoc_from_induction : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof. (* 在这里填写 *) Admitted.

Theorem S_injective_from_tactics : forall (n m : nat),
  S n = S m ->
  n = m.
Proof. (* 在这里填写 *) Admitted.

Theorem or_distributes_over_and_from_logic : forall P Q R : Prop,
    P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 搜索策略 *)

(** 刚讨论的自动求解器能在特定领域中找到证明。它们中的一些
    可能会关注局部假设，但总体上并不使用我们证明过的自定义引理，
    也不使用所加载的库提供的引理。

    Rocq 提供的另一类自动化做的正是这件事：[auto] 策略及其变体
    搜索可以由假设与引理拼装而成的证明。 *)

(* ================================================================= *)
(** ** [auto] 策略 *)

(** 直到本章，证明脚本大多按名字应用相关的假设或引理，
    而且一次只应用一个。 *)

Example auto_example_1 : forall (P Q R: Prop),
  (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  intros P Q R H1 H2 H3.
  apply H2. apply H1. apply H3.
Qed.

(** [auto] 策略替我们【搜索】能证明目标的应用序列，把我们从
    这种苦差事中解放出来： *)

Example auto_example_1' : forall (P Q R: Prop),
  (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  auto.
Qed.

(** 凡能由下列手段的任意组合解出的目标，[auto] 策略都能解决：
     - [intros] 与
     - [apply]（默认用局部语境中的假设）。 *)

(** 使用 [auto] 总是「安全」的：它永不失败，也永不改变
    证明状态。要么完全解决当前目标，要么什么也不做。 *)

(** 下面是更有趣的示例，展示 [auto] 的威力： *)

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

(** 原则上，证明搜索可能耗时任意久，因此 [auto] 默认搜索深度有
    上限。 *)

Example auto_example_3 : forall (P Q R S T U: Prop),
  (P -> Q) ->
  (Q -> R) ->
  (R -> S) ->
  (S -> T) ->
  (T -> U) ->
  P ->
  U.
Proof.
  (* 无法解决目标时，[auto] 什么也不做 *)
  auto.
  (* 可选参数说明搜索多深（默认为 5） *)
  auto 6.
Qed.

(** [auto] 策略同时考虑当前语境中的假设，以及一个包含其他引理与
    构造子的【提示数据库|Hint Database】。关于相等与逻辑运算符的
    一些常见事实默认已装入该数据库。 *)

Example auto_example_4 : forall P Q R : Prop,
  Q ->
  (Q -> R) ->
  P \/ (Q /\ R).
Proof. auto. Qed.

(** 若想看 [auto] 用了哪些事实，可改用 [info_auto]。 *)

Example auto_example_5 : 2 = 2.
Proof.
  (* [auto] 包含 [reflexivity]，因为 [eq_refl] 在提示数据库中。 *)
  info_auto.
Qed.

(** 我们可以写成 [auto using t] 的形式，只在某一次 [auto] 调用
    期间把定理 [t] 加入提示数据库。 *)

Lemma le_antisym : forall n m: nat, (n <= m /\ m <= n) -> n = m.
Proof. intros. lia. Qed.

Example auto_example_6 : forall n m p : nat,
  (n <= p -> (n <= m /\ m <= n)) ->
  n <= p ->
  n = m.
Proof.
  auto using le_antisym.
Qed.

(** 当然，在任一给定的开发中，很可能有些构造子与引理
    在证明里用得很多。我们可以写

      Create HintDb db.

    创建名为 [db] 的数据库，再写

      Hint Resolve T : db.

    把 [T] 加入数据库，其中 [T] 是顶层定理，或归纳定义命题的
    构造子（即任何类型为蕴含的东西）。写 [auto with db] 即可
    告诉 [auto] 使用该数据库。严格说来，创建数据库是可选的：
    Rocq 会在我们首次使用 [Hint] 时自动创建它。 *)

Create HintDb le_db.
Hint Resolve le_antisym : le_db.

Example auto_example_6' : forall n m p : nat,
  (n <= p -> (n <= m /\ m <= n)) ->
  n <= p ->
  n = m.
Proof.
  auto with le_db.
Qed.

(** 作为简写，可写

      Hint Constructors c : db.

    告诉 Rocq 对 [c] 归纳定义的【所有】构造子都做一次
    [Hint Resolve]。

    有时还需要加入

      Hint Unfold d : db.

    其中 [d] 是已定义符号，好让 [auto] 知道展开 [d] 的用法，
    从而多一些应用已知引理的机会。 *)

Definition is_fortytwo x := (x = 42).

Example auto_example_7: forall x,
  (x <= 42 /\ 42 <= x) -> is_fortytwo x.
Proof.
  auto.  (* 什么也不做 *)
Abort.

Hint Unfold is_fortytwo : le_db.

Example auto_example_7' : forall x,
  (x <= 42 /\ 42 <= x) -> is_fortytwo x.
Proof. info_auto with le_db. Qed.

(** [auto] 总会使用的「全局」数据库名为 [core]。你可以往里加
    自己的提示，但 Rocq 手册不鼓励这样做，更倾向于为特定的开发
    建立专用数据库。许多重要的库都有自己的提示数据库，可以挂上：
    [arith]、[bool]、[datatypes]（含列表）等。 *)

Example auto_example_8 : forall (n m : nat),
    n + m = m + n.
Proof.
  auto. (* 无进展 *)
  info_auto with arith. (* 使用 [Nat.add_comm] *)
Qed.

(** **** 练习： 3 stars，标准 (re_opt_match_auto) *)

(** 用 [auto] 进一步缩短 [re_opt_match] 的证明。去掉所有 [apply]
    的使用，从而无需指名关于正则表达式的具体构造子与引理。
    证明脚本的行数不会减少太多，因为 [auto] 自己找不到
    [induction]、[destruct] 或 [inversion] 的机会。

    提示：仍然采用自底向上的方法。始终保持证明能编译。
    你也许会发现，回到原来那个很长的证明再逐步缩短，
    比从 [re_opt_match'] 出发更容易；不过两种做法都可行。 *)

Lemma re_opt_match'' : forall T (re: reg_exp T) s,
  s =~ re -> s =~ re_opt re.
Proof.
(* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_re_opt_match'' : option (nat*string) := None.
(** [] *)

(** **** 练习： 3 stars，高级，可选 (pumping_redux)

    用 [auto]、[lia] 与本章其他有用的策略，缩短[IndProp]中
    弱抽泵引理练习的证明（或「官方」解答中的证明）。 *)

Import Pumping.

Lemma weak_pumping : forall T (re : reg_exp T) s,
    s =~ re ->
    pumping_constant re <= length s ->
    exists s1 s2 s3,
      s = s1 ++ s2 ++ s3 /\
        s2 <> [] /\
        forall m, s1 ++ napp m s2 ++ s3 =~ re.

Proof.
(* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_pumping_redux : option (nat*string) := None.
(** [] *)

(** **** 练习： 3 stars，高级，可选 (pumping_redux_strong)

    用 [auto]、[lia] 与本章其他有用的策略，缩短[IndProp]中
    更强抽泵引理练习的证明（或「官方」解答中的证明）。 *)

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

(* ================================================================= *)
(** ** [eauto] 变体 *)

(** [auto]（以及 [apply] 等其他策略）有一个变体，能让
    量词的实例化推迟。为说明这一特性，再来看这个简单示例： *)

Example trans_example1:  forall a b c d,
    a <= b + b * c  ->
    (1 + c) * b <= d ->
    a <= d.
Proof.
  intros a b c d H1 H2.
  apply Nat.le_trans with (b + b * c).
    (* ^ 我们必须给出中间值 *)
  - apply H1.
  - simpl in H2. rewrite mul_comm. apply H2.
Qed.

(** 证明的第一步必须显式给出一个偏长的表达式，
    帮 Rocq 为 [le_trans] 实例化一个「隐藏」参数。之所以如此，
    是因为 [le_trans] 的定义……

    le_trans : forall m n o : nat, m <= n -> n <= o -> m <= o

    对不出现在其结论中的变量 [n] 做了量化。因此把结论与目标
    状态统一，并不能帮 Rocq 为这个变量找到合适的值。若省略
    [with]，此步会失败
    （"Error: Unable to find an instance for the variable [n]"）。

    我们已经知道一种避免显式 [with] 子句的办法：把 [H1] 作为
    [le_trans] 的（第一个）显式参数给出。不过还有另一种办法，
    就是用 [eapply] 策略： *)

Example trans_example1':  forall a b c d,
    a <= b + b * c  ->
    (1 + c) * b <= d ->
    a <= d.
Proof.
  intros a b c d H1 H2.
  eapply Nat.le_trans. (* 1 *)
  - apply H1. (* 2 *)
  - simpl in H2. rewrite mul_comm. apply H2.
Qed.

(** [eapply H] 与 [apply H] 行为相同，只有一点不同：
    把目标与 [H] 的结论统一之后，它不会费心检查统一过程中
    引入的变量是否都得到了具体取值。

    若单步走完上面的证明，你会看到位置 [1] 的目标在两个
    子目标中都提到【存在性变量|Existential Variable】[?n]。
    下一步（位置 [2]）把 [?n] 换成一个具体的值。
    开始处理第二个子目标（位置 [3]）时，其中的 [?n]
    已换成它在第一个子目标中得到的那个值。 *)

(** 迄今见过的若干策略，包括 [exists]、[constructor] 与
    [auto]，都有 [e...] 变体。例如，下面是一个用 [eauto] 的证明： *)

Example trans_example2:  forall a b c d,
    a <= b + b * c  ->
    b + b * c <= d ->
    a <= d.
Proof.
  intros a b c d H1 H2.
  info_eauto using Nat.le_trans.
Qed.

(** [eauto] 策略与 [auto] 相同，只是它用 [eapply] 而非
    [apply]。

    专业提示：有人可能以为，既然 [eapply] 与 [eauto] 比 [apply]
    与 [auto] 更强，就该一直用它们。不幸的是，它们也明显更慢，
    尤其是 [eauto]。Rocq 专家多数时候仍用 [apply] 与 [auto]，
    只在普通变体不够用时才切换到带 [e] 的变体。 *)

(* ################################################################# *)
(** * Ltac：策略语言 *)

(** 我们一直在用的多数策略是用 OCaml 实现的，它们在那里
    可以通过 API 在底层访问 Rocq 的内部结构。但对普通的 Rocq
    用户来说，这很少值得费这个劲。

    Rocq 有一门高层语言 Ltac，可以在 Rocq 自身中编写新策略，
    而不必转投 OCaml。其实我们一直在用 Ltac：只要处于证明模式，
    我们写的就是 Ltac 程序。这些程序最简单地看，只是对内置策略
    的调用。本章开头学的泛策略构造也属于 Ltac。

    接下来，我们讲如何用 Ltac 减少必须亲笔写出的证明脚本量。 *)

(* ================================================================= *)
(** ** Ltac 函数 *)

(** 这里有一个简单的 [Ltac] 示例： *)

Ltac simpl_and_try tac := simpl; try tac.

(** 这定义了名为 [simpl_and_try] 的新策略，它以策略 [tac]
    为参数，定义上等价于 [simpl; try tac]。于是在证明中写
    "[simpl_and_try reflexivity.]" 就等同于写
    "[simpl; try reflexivity.]" *)

Example sat_ex1 : 1 + 1 = 2.
Proof. simpl_and_try reflexivity. Qed.

Example sat_ex2 : forall (n : nat), 1 - 1 + n + 1 = 1 + n.
Proof. simpl_and_try reflexivity. lia. Qed.

(** 当然，那个小策略没那么有用。但它表明：我们可以
    参数化 Ltac 定义的策略，而且它们的体本身就是在证明语境中
    运行的策略。因此 Ltac 可用来创建作用于策略的函数。 *)

(** 为得到更有用的策略，下面考虑[Basics]中的三个证明，
    看看它们在结构上何等相似： *)

Theorem plus_1_neq_0 : forall n : nat,
  (n + 1) =? 0 = false.
Proof.
  intros n. destruct n.
  - reflexivity.
  - reflexivity.
Qed.

Theorem negb_involutive : forall b : bool,
  negb (negb b) = b.
Proof.
  intros b. destruct b.
  - reflexivity.
  - reflexivity.
Qed.

Theorem andb_commutative : forall b c, andb b c = andb c b.
Proof.
  intros b c. destruct b.
  - destruct c.
    + reflexivity.
    + reflexivity.
  - destruct c.
    + reflexivity.
    + reflexivity.
Qed.

(** 我们可以把公共结构提取出来：

    - 做一次 [destruct]。

    - 对每个分支，若可能就用 [reflexivity] 收尾。 *)

Ltac destructpf x :=
  destruct x; try reflexivity.

Theorem plus_1_neq_0' : forall n : nat,
    (n + 1) =? 0 = false.
Proof. intros n; destructpf n. Qed.

Theorem negb_involutive' : forall b : bool,
  negb (negb b) = b.
Proof. intros b; destructpf b. Qed.

Theorem andb_commutative' : forall b c, andb b c = andb c b.
Proof.
  intros b c; destructpf b; destructpf c.
Qed.

(** **** 练习： 1 star，标准 (andb3_exchange)

    只用 [intros] 与 [destructpf] 重新证明[Basics]中的
    下列定理，并写出一击证明。 *)

Theorem andb3_exchange :
  forall b c d, andb (andb b c) d = andb (andb b d) c.
Proof. (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (andb_true_elim2)

    [Basics]中的下列定理不能用 [destructpf] 证明。 *)

Theorem andb_true_elim2 : forall b c : bool,
  andb b c = true -> c = true.
Proof.
  intros b c. destruct b eqn:Eb.
  - simpl. intros H. rewrite H. reflexivity.
  - simpl. intros H. destruct c eqn:Ec.
    + reflexivity.
    + rewrite H. reflexivity.
Qed.

(** 取消下面 [destructpf'] 定义的注释，并定义你自己改进版的
    [destructpf]。用它证明该定理。 *)

(*
Ltac destructpf' x := ...
*)

(** 你的一击证明应只需 [intros] 与 [destructpf']。 *)

Theorem andb_true_elim2' : forall b c : bool,
    andb b c = true -> c = true.
Proof. (* 在这里填写 *) Admitted.

(** 再检查一下：[intros] 与新的 [destructpf'] 是否仍足以证明
    更早的那个定理？也就是说，改进后的策略是否仍足够一般、
    能一击证明它： *)

Theorem andb3_exchange' :
  forall b c d, andb (andb b c) d = andb (andb b d) c.
Proof. (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** Ltac 模式匹配 *)

(** 这是我们在许多简单归纳证明中见过的另一个常见证明模式： *)

Theorem app_nil_r : forall (X : Type) (lst : list X),
    lst ++ [] = lst.
Proof.
  intros X lst. induction lst as [ | h t IHt].
  - reflexivity.
  - simpl. rewrite IHt. reflexivity.
Qed.

(** 在 [rewrite] 的那个位置，我们没法把 [t] 替换掉：
    它出现在归纳假设 [IHt : t ++ [] = t] 中等式的两边。
    在 Ltac 策略里，怎样才能挑出该改写哪个假设？

    为解决这个问题以及其他问题，Ltac 提供了模式匹配策略
    [match goal]。它允许我们对【证明状态】匹配，而非对程序匹配。 *)

Theorem match_ex1 : True.
Proof.
  match goal with
  | [ |- True ] => apply I
  end.
Qed.

(** 语法与 Gallina（Rocq 的项语言）中的 [match] 相似，
    但有一些新特点：

    - 这里的 [goal] 是关键字，并非被匹配的表达式。它表示
      对证明状态匹配，不对程序项匹配。

    - 模式外面的方括号常常可以省略，但它们确实便于从视觉上
      区分代码中哪一部分是模式。

    - 【十字转门|Turnstile】符号 [|-] 把假设模式（如果有）
      与结论模式分开。它对应 IDE 在证明状态中显示的那条大横线：
      假设在它左边，结论在它右边。

    - 模式中的假设不必完整描述证明状态中出现的所有假设。
      证明状态中另有不匹配任何模式的假设，也没关系。
      要点是让 [match goal] 挑出感兴趣的特定假设，
      而非完整指定证明状态。

    - 分支的右侧是要运行的策略，而非程序项。

    因此上面的单个分支所指定的是：匹配结论为 [True]、
    假设可以是任何东西的目标。若匹配成功，就运行 [apply I]。 *)

(** 可能有多个分支，按顺序尝试。 *)

Theorem match_ex2 : True /\ True.
Proof.
  match goal with
  | [ |- True ] => apply I
  | [ |- True /\ True ] => split; apply I
  end.
Qed.

(** 为查看正在尝试哪些分支，插入恒等策略 [idtac] 的调用会
    有帮助。它可选地接受一个参数，作为调试信息打印出来。 *)

Theorem match_ex2' : True /\ True.
Proof.
  match goal with
  | [ |- True ] => idtac "branch 1"; apply I
  | [ |- True /\ True ] => idtac "branch 2"; split; apply I
  end.
Qed.

(** 只有第二个分支被尝试；第一个分支与目标不匹配。 *)

(** 策略 [match goal] 的语义与项 [match] 的语义有一大
    差别。对后者，选中的是第一个匹配的模式，其后的分支永不再
    考虑。事实上，若已知后面的分支冗余，还会报错。 *)

Fail Definition redundant_match (n : nat) : nat :=
  match n with
  | x => x
  | 0 => 1
  end.

(** 但对 [match goal]，若某个分支的策略失败，模式匹配会
    继续尝试下一个分支，直到某个分支成功，或所有分支都失败。 *)

Theorem match_ex2'' : True /\ True.
Proof.
  match goal with
  | [ |- _ ] => idtac "branch 1"; apply I
  | [ |- True /\ True ] => idtac "branch 2"; split; apply I
  end.
Qed.

(** 第一个分支被尝试但失败，随后第二个分支被尝试并成功。
    若所有分支都失败，则 [match goal] 失败。 *)

Theorem match_ex2''' : True /\ True.
Proof.
  Fail match goal with
  | [ |- _ ] => idtac "branch 1"; apply I
  | [ |- _ ] => idtac "branch 2"; apply I
  end.
Abort.

(** 接下来，我们试着对假设匹配。我们可以像下面的 [H]
    那样绑定一个假设名，并在分支右侧使用这个名字。 *)

Theorem match_ex3 : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  match goal with
  | [ H : _ |- _ ] => apply H
  end.
Qed.

(** 假设的实际名字当然是 [HP]，但模式把它绑定为 [H]。
    用 [idtac] 甚至能观察实际名字：单步走下面的证明会打印 "HP"。 *)

Theorem match_ex3' : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  match goal with
  | [ H : _ |- _ ] => idtac H; apply H
  end.
Qed.

(** 接下来一段时间我们还会继续用 [idtac] 观察
    [match goal] 的行为，但要注意：下列各例的成功证明
    并不需要它。

    若有多个假设都匹配，Ltac 会选哪一个？这与对项做普通
    [match] 有一大差别：Ltac 会尝试所有可能的匹配，直到某个
    成功（或全部失败）。 *)

Theorem match_ex4 : forall (P Q : Prop), P -> Q -> P.
Proof.
  intros P Q HP HQ.
  match goal with
  | [ H : _ |- _ ] => idtac H; apply H
  end.
Qed.

(** 该例先打印 "HQ"，再打印 "HP"。Ltac 先匹配最近引入的
    假设 [HQ] 并尝试应用它。这并没有解决目标。于是 Ltac【回溯】，
    尝试次近的匹配假设 [HP]。应用它则成功了。 *)

(** 但若没有成功的假设，整个匹配会失败： *)

Theorem match_ex5 : forall (P Q R : Prop), P -> Q -> R.
Proof.
  intros P Q R HP HQ.
  Fail match goal with
  | [ H : _ |- _ ] => idtac H; apply H
  end.
Abort.

(** 到目前为止，我们对「如何匹配假设」要求得并不高。
    我们用过的【通配符|Wildcard】（又称【百搭|Joker】）模式
    能匹配一切。若改用【元变量|Metavariable】，还能更具体一些： *)

Theorem match_ex5 : forall (P Q : Prop), P -> Q -> P.
Proof.
  intros P Q HP HQ.
  match goal with
  | [ H : ?X |- ?X ] => idtac H; apply H
  end.
Qed.

(** 注意这次 [idtac] 打印的唯一假设是 [HP]。[HQ] 被排除，
    因为它不具有 [?X |- ?X] 的形式。

    该模式中出现的 [?X] 是【元变量】，代表同一个项：
    它既是假设 [H] 的类型，也是目标的结论。

    （[match goal] 的语法要求用 [?] 区分元变量与作用域中可能
    出现的其他标识符。不过 [?] 只用在模式中；在分支右侧，
    实际上必须去掉 [?]。） *)

(** 现在又看到 [match goal] 与对项的普通 [match] 的
    另一处不同：[match goal] 允许元变量在模式中多次出现，
    且每次都代表同一个项。普通 [match] 不允许这样做： *)

Fail Definition dup_first_two_elts (lst : list nat) :=
  match lst with
  | x :: x :: _ => true
  | _ => false
  end.

(** 其技术术语叫【线性|Linearity】：普通 [match] 要求模式变量
    是线性的，即只使用一次。策略 [match goal] 允许非线性的
    元变量，即它们可以在模式中多次使用，且每次都必须绑定
    同一个项。 *)

(** 既然已经了解了一点 [match goal]，我们回到一些简单归纳的
    证明模式上来： *)

Theorem app_nil_r' : forall (X : Type) (lst : list X),
    lst ++ [] = lst.
Proof.
  intros X lst. induction lst as [ | h t IHt].
  - reflexivity.
  - simpl. rewrite IHt. reflexivity.
Qed.

(** 用 [match goal]，可以自动化该证明模式： *)

Ltac simple_induction t :=
  induction t; simpl;
  try match goal with
      | [H : _ = _ |- _] => rewrite H
      end;
  reflexivity.

Theorem app_nil_r'' : forall (X : Type) (lst : list X),
    lst ++ [] = lst.
Proof.
  intros X lst. simple_induction lst.
Qed.

(** 效果很好！下面是另外两个遵循同一模式的证明。 *)

Theorem add_assoc'' : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof.
  intros n m p. induction n.
  - reflexivity.
  - simpl. rewrite IHn. reflexivity.
Qed.

Theorem add_assoc''' : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof.
  intros n m p. simple_induction n.
Qed.

Theorem plus_n_Sm : forall n m : nat,
    S (n + m) = n + (S m).
Proof.
  intros n m. induction n.
  - reflexivity.
  - simpl. rewrite IHn. reflexivity.
Qed.

Theorem plus_n_Sm' : forall n m : nat,
    S (n + m) = n + (S m).
Proof.
  intros n m. simple_induction n.
Qed.

(* ================================================================= *)
(** ** 用 [match goal] 证明重言式 *)

(** 可以在 Rocq 的 GitHub 仓库 [theories/Init/Tauto.v] 中找到
    [intuition] 的 Ltac 源码。它的核心是一个大循环，不断运行
    [match goal] 找出可 [apply] 与 [destruct] 的命题。

    我们来构建自己的简化版 [intuition]，即一个「仿制品」。
    先从蕴含开始： *)

Ltac imp_intuition :=
  repeat match goal with
         | [ H : ?P |- ?P ] => apply H
         | [ |- forall _, _ ] => intro
         | [ H1 : ?P -> ?Q, H2 : ?P |- _ ] => apply H1 in H2
         end.

(** 该策略反复对目标匹配，直到匹配不再取得进展。每一步中，
    [match goal] 会做三件事之一：

    - 发现结论已经在假设里，此时目标就完成了。

    - 发现结论是一个量化式，此时把它引入。由于蕴含 [P -> Q]
      本身就是量化式 [forall (_ : P), Q]，这种情形也负责引入
      蕴含。

    - 发现假设中有两个形如 [?P -> ?Q] 与 [?P] 的公式。
      这是我们第一次看到同时对两个假设做匹配的例子。
      注意元变量 [?P] 又一次是非线性的：同一个公式必须出现在
      两个不同的假设中。此时策略用正向推理把假设 [H2]
      变成 [?Q]。

    现在我们已经能用这个策略证明许多定理了： *)

Example imp1 : forall (P : Prop), P -> P.
Proof. imp_intuition. Qed.

Example imp2 : forall (P Q : Prop), P -> (P -> Q) -> Q.
Proof. imp_intuition. Qed.

Example imp3 : forall (P Q R : Prop), (P -> Q -> R) -> (Q -> P -> R).
Proof. imp_intuition. Qed.

(** 假设我们要添加一个新的逻辑联结词：[nor]，即「非或」联结词。 *)

Inductive nor (P Q : Prop) :=
| stroke : ~P -> ~Q -> nor P Q.

Theorem nor_not_or : forall (P Q : Prop),
    nor P Q -> ~ (P \/ Q).
Proof.
  intros. destruct H. unfold not. intros. destruct H. auto. auto.
Qed.

Theorem nor_comm : forall (P Q : Prop),
    nor P Q <-> nor Q P.
Proof.
  intros P Q. split.
  - intros H. destruct H. apply stroke; assumption.
  - intros H. destruct H. apply stroke; assumption.
Qed.

Theorem nor_not : forall (P : Prop),
    nor P P <-> ~P.
Proof.
  intros P. split.
  - intros H. destruct H. assumption.
  - intros H. apply stroke; assumption.
Qed.

(** **** 练习： 4 stars，高级 (nor_intuition) *)

(** 创建你自己的策略 [nor_intuition]。它应能全自动证明上面三个
    定理，即 [nor_not_and]、[nor_comm] 与 [nor_not]。解答中不得
    使用 [intuition] 或任何其他自动求解器。

    先复制 [imp_intuition] 的代码作为起点。然后需要扩展它，
    以处理合取、否定、双蕴含与 [nor]。 *)

(* Ltac nor_intuition := ... *)

(** 下面三个定理，以及涉及这些逻辑联结词的许多其他定理，
    应只需 [Proof. nor_intuition. Qed.] 即可证明。 *)

Theorem nor_comm' : forall (P Q : Prop),
    nor P Q <-> nor Q P.
Proof. (* 在这里填写 *) Admitted.

Theorem nor_not' : forall (P : Prop),
    nor P P <-> ~P.
Proof. (* 在这里填写 *) Admitted.

Theorem nor_not_and' : forall (P Q : Prop),
    nor P Q -> ~ (P /\ Q).
Proof. (* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_nor_intuition : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 复习 *)

(** 本章学了许多新特性与新策略：

    - [try]、[;]、[repeat]

    - [assumption]、[contradiction]、[subst]、[constructor]

    - [lia]、[congruence]、[intuition]

    - [auto]、[eauto]、[eapply]

    - Ltac 函数与 [match goal] *)

(* 2026-12-03 20:26 *)
