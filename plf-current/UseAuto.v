(** * UseAuto: Rocq 证明中自动化的理论与实践 *)
(* 本章由 Arthur Chargueraud 编写并维护 *)

(** 在机器检验的证明中，每个细节都必须得到论证，
    这可能导致庞大的证明脚本。幸运的是，Rocq 带有
    【证明搜索|Proof Search】机制和若干【判定过程|Decision Procedure】，
    使系统能自动合成简单的证明片段。
    【自动化|Automation】设置得当时威力巨大。
    本章的目的在于解释 Rocq 中自动化工作的基本原理。

    本章分为两部分。第一部分聚焦一个叫「证明搜索」的一般机制。
    简言之，证明搜索就是朴素地尝试以所有可能的方式
    应用【引理|Lemma】与假设。第二部分描述「判定过程」，
    即非常擅长解决落在 Rocq 逻辑某些特定片段中的
    证明义务的策略。

    本章使用的许多示例是为了说明自动化特定方面而编造的小引理。
    这些示例与《软件基础》课程的其余部分完全独立。
    本章还含有一些较大的示例，用来解释
    如何在真实证明中使用自动化。
    这些示例取自课程的其他章节（大多来自 STLC），
    我们所展示的证明使用了 [LibTactics.v] 库中的策略，
    该库在 [UseTactics] 一章中介绍。 *)

From Stdlib Require Import Arith.

Set Warnings "-parsing".
From PLF Require Import Maps.
From PLF Require Import Smallstep.
From PLF Require Import LibTactics.
From PLF Require Stlc.
From PLF Require Imp.

From Stdlib Require Import List.


(* ################################################################# *)
(** * 证明搜索的基本特性 *)

(** 证明搜索的思路是把一串应用引理与假设的策略
    换成对单个策略的调用，例如 [auto]。
    这种形式的证明自动化省去了大量精力。
    它通常让证明脚本短得多，也更能经受改动。
    若对某个定义做一点小改动，
    利用了自动化的证明很可能完全无需修改。
    当然，使用过多自动化是坏主意。
    当证明脚本不再记录证明的主要论证时，
    定义改动导致它损坏后就难以修复。
    总体而言，合理使用自动化通常收益很大，
    因为它在构建证明脚本以及随后维护这些脚本上
    都节省大量时间。 *)

(* ================================================================= *)
(** ** 证明搜索的威力 *)

(** 我们将研究四种证明搜索策略：[auto]、[eauto]、
    [iauto] 与 [jauto]。[auto] 与 [eauto] 是 Rocq 内建的。
    策略 [iauto] 是内建策略 [try solve [intuition eauto]] 的简写。
    策略 [jauto] 定义于库 [LibTactics] 中，
    它只是在调用 [eauto] 之前对目标做若干预处理。
    本章的目标是解释证明搜索的一般原理，
    并给出【经验法则|Rule of Thumb】，用以判断
    上面提到的四种策略中哪一种最适合解决给定目标。

    证明搜索是效率与表达力之间的折衷，
    即策略能解出的目标有多复杂
    与策略终止所需时间多少之间的权衡。
    策略 [auto] 只使用基本策略 [reflexivity]、
    [assumption] 与 [apply] 来构造证明。
    策略 [eauto] 还能利用 [eapply]。
    策略 [jauto] 扩展了 [eauto]，
    能打开语境中出现的【合取|Conjunction】
    与【存在量化|Existential Quantification】。
    策略 [iauto] 能相当聪明地处理合取、
    【析取|Disjunction】与【否定|Negation】；
    然而它无法从语境中打开存在量化。
    另外，当目标含有多个析取时，
    [iauto] 通常会变得很慢。

    注意，证明搜索策略从不执行任何【改写|Rewrite】步骤
    （策略 [rewrite]、[subst]），
    也不对任意数据结构或性质做任何
    【分类讨论|Case Analysis】（策略 [destruct] 与 [inversion]），
    也不做任何【归纳|Induction】证明（策略 [induction]）。
    所以，证明搜索其实是用来自动化证明各分支的最后几步的。
    它无法发现证明的整体结构。 *)

(* ================================================================= *)
(** ** 基础 *)

(** 策略 [auto] 能解出可用一串 [intros]、[apply]、
    [assumption] 与 [reflexivity] 证明的目标。
    下面是两个示例。第一个显示 [auto]
    能在任何时候调用 [reflexivity]。
    事实上，调用 [reflexivity] 总是 [auto] 首先尝试做的事。 *)

Lemma solving_by_reflexivity :
  2 + 3 = 5.
Proof. auto. Qed.

(** 第二个示例演示一个需要连续两次调用 [apply] 的证明。
    目标是证明：若对任意 [n] 有 [Q n] 蕴含 [P n]，
    且对任意 [n] 有 [Q n] 成立，则 [P 2] 成立。 *)

Lemma solving_by_apply : forall (P Q : nat->Prop),
  (forall n, Q n -> P n) ->
  (forall n, Q n) ->
  P 2.
Proof. auto. (* [info_auto] *) Qed.

(** 若我们想看 [auto] 得出了什么样的证明，
    可用下面的命令查看生成的【证明项|Proof Term】：

       [Print solving_by_apply.]

   证明项是：

   [fun (P Q : nat -> Prop) (H : forall n : nat, Q n -> P n) (H0 : forall n : nat, Q n)
     => H 2 (H0 2)]

   这实质上意味着 [auto] 应用了假设 [H]（第一个），
   然后应用了假设 [H0]（第二个）。

   更实用的办法是调用策略 [info_auto]，
   它会显示 [auto] 用来完成证明的证明脚本。 *)

(** 策略 [auto] 能调用 [apply] 但不能调用 [eapply]。
    所以，[auto] 无法利用那些【实例化|Instantiation】不能从证明目标
    直接推导出的引理。要利用这样的引理，
    需要调用策略 [eauto]，它能调用 [eapply]。

    在下面的示例中，第一个假设断言：对某个 [m]，
    当 [Q m] 为真时 [P n] 为真；
    而目标是证明 [Q 1] 蕴含 [P 2]。
    这一蕴含可由假设直接得到，只需把 [m] 实例化为值 [1]。
    下面的证明脚本显示 [eauto] 能成功解出目标，
    而 [auto] 则做不到。 *)

Lemma solving_by_eapply : forall (P Q : nat->Prop),
  (forall n m, Q m -> P n) ->
  Q 1 ->
  P 2.
Proof. auto. eauto. Qed.


(* ================================================================= *)
(** ** 合取 *)

(** 到目前为止，我们看到 [eauto] 比 [auto] 强，
    体现在它能处理 [eapply]。
    同样地，我们将看到 [jauto] 与 [iauto]
    比 [auto] 与 [eauto] 强在哪里，
    即它们对合取提供更好的支持。 *)

(** 策略 [auto] 与 [eauto] 能证明形如 [F /\ F'] 的目标，
    其中 [F] 与 [F'] 是两个命题，
    只要当前语境中 [F] 与 [F'] 都可证即可。
    下面是一例。 *)

Lemma solving_conj_goal : forall (P : nat->Prop) (F : Prop),
  (forall n, P n) ->
  F ->
  F /\ P 2.
Proof. auto. Qed.

(** 然而，当一条假设是合取时，
    [auto] 与 [eauto] 无法利用这个合取。
    [eauto] 能证明非常复杂的目标，
    却无法证明 [F /\ F'] 蕴含 [F]，
    这一点起初可能相当令人惊讶。
    策略 [iauto] 与 [jauto] 能分解语境中的合取。
    下面是一例。 *)

Lemma solving_conj_hyp : forall (F F' : Prop),
  F /\ F' ->
  F.
Proof. auto. eauto. jauto. (* 或 [iauto] *) Qed.

(** 策略 [jauto] 的实现是先调用一个叫 [jauto_set]
    的预处理策略，再调用 [eauto]。
    所以，要理解 [jauto] 如何工作，
    可以直接调用策略 [jauto_set]。 *)

Lemma solving_conj_hyp' : forall (F F' : Prop),
  F /\ F' ->
  F.
Proof. intros. jauto_set. eauto. Qed.

(** 接下来是一个更复杂、可由 [iauto] 与 [jauto] 解出的目标。 *)

Lemma solving_conj_more : forall (P Q R : nat->Prop) (F : Prop),
  (F /\ (forall n m, (Q m /\ R n) -> P n)) ->
  (F -> R 2) ->
  Q 1 ->
  P 2 /\ F.
Proof. jauto. (* 或 [iauto] *) Qed.

(** [iauto] 与 [jauto] 的策略是先对顶层合取
    做全局分析，然后调用 [eauto]。
    因此，这两个策略不擅长处理
    作为某条全称量化假设之结论出现的合取。
    下面的示例说明了 Rocq 证明搜索机制的一个普遍弱点。 *)

Lemma solving_conj_hyp_forall : forall (P Q : nat->Prop),
  (forall n, P n /\ Q n) ->
  P 2.
Proof.
  auto. eauto. iauto. jauto.
  (* 都不行，所以我们得手工做一部分工作 *)
  intros. destruct (H 2). auto.
Qed.

(** 这种情形略显遗憾，因为自动化能证明下面这个
    非常相似的目标。唯一的区别是
全称量化被分配进了合取之中。 *)

Lemma solved_by_jauto : forall (P Q : nat->Prop) (F : Prop),
  (forall n, P n) /\ (forall n, Q n) ->
  P 2.
Proof. jauto. (* 或 [iauto] *) Qed.

(* ================================================================= *)
(** ** 析取 *)

(** 策略 [auto] 与 [eauto] 能处理出现在目标中的析取。 *)

Lemma solving_disj_goal : forall (F F' : Prop),
  F ->
  F \/ F'.
Proof. auto. Qed.

(** 然而，只有 [iauto] 能自动处理
    出现在语境中的析取上的推理。
    例如，[iauto] 能证明 [F \/ F'] 蕴含 [F' \/ F]。 *)

Lemma solving_disj_hyp : forall (F F' : Prop),
  F \/ F' ->
  F' \/ F.
Proof. auto. eauto. jauto. iauto. Qed.

(** 更一般地，[iauto] 能处理合取、析取与否定的复杂组合。
    下面是一例。 *)

Lemma solving_tauto : forall (F1 F2 F3 : Prop),
  ((~F1 /\ F3) \/ (F2 /\ ~F3)) ->
  (F2 -> F1) ->
  (F2 -> F3) ->
  ~F2.
Proof. iauto. Qed.

(** 然而，[iauto] 能自动对析取做分类讨论这一能力
    也有其坏处：[iauto] 可能非常慢。
    若语境含有若干带析取的假设，
    [iauto] 通常会产生指数数量的【子目标|Subgoal】，
    并在每个子目标上调用 [eauto]。
    [jauto] 相比 [iauto] 的一大优势是
    它从不花费时间做这类分类讨论。 *)

(* ================================================================= *)
(** ** 存在量化 *)

(** 策略 [eauto]、[iauto] 与 [jauto]
    能证明结论为存在量化的目标。
    例如，若目标是 [exists x, f x]，
    策略 [eauto] 会引入一个【存在性变量|Existential Variable】
    （比如 [?25]）来代替 [x]。
    剩下的目标是 [f ?25]，
    [eauto] 会尝试解出这个目标，
    允许自己把 [?25] 实例化为任何合适的值。
    例如，若已有假设 [f 2]，
    则变量 [?25] 被实例化为 [2]，目标得解，如下所示。 *)

Lemma solving_exists_goal : forall (f : nat->Prop),
  f 2 ->
  exists x, f x.
Proof.
  auto. (* 注意 [auto] 不处理存在量化， *)
  eauto. (* 而 [eauto]、[iauto] 与 [jauto] 能解出目标 *)
Qed.

(** [jauto] 相比其他证明搜索策略的一大优势是
    它能利用存在量化的假设，
    即形如 [exists x, P] 的假设。 *)

Lemma solving_exists_hyp : forall (f g : nat->Prop),
  (forall x, f x -> g x) ->
  (exists a, f a) ->
  (exists a, g a).
Proof.
  auto. eauto. iauto. (* 这些策略全部失败， *)
  jauto.              (* 而 [jauto] 成功。 *)
  (* 细节可运行 [intros. jauto_set. eauto] *)
Qed.

(* ================================================================= *)
(** ** 否定 *)

(** 策略 [auto] 与 [eauto] 在处理否定方面存在一些局限，
    主要与下面的事实有关：否定写作 [~ P]，
    定义为 [P -> False]，
    而这个定义的展开不会自动进行。
    考虑下面的示例。 *)

Lemma negation_study_1 : forall (P : nat->Prop),
  P 0 ->
  (forall x, ~ P x) ->
  False.
Proof.
  intros P H0 HX.
  eauto. (* 它看不出 [HX] 可用 *)
  unfold not in *. eauto.
Qed.

(** 因此，策略 [iauto] 与 [jauto]
    在预处理中会系统地调用 [unfold not in *]。
    所以，它们能立刻解出前面的目标。 *)

Lemma negation_study_2 : forall (P : nat->Prop),
  P 0 ->
  (forall x, ~ P x) ->
  False.
Proof. jauto. (* 或 [iauto] *) Qed.

(** 后面我们还会回到证明搜索
    对定义展开的行为这一话题。 *)

(* ================================================================= *)
(** ** 等式 *)

(** Rocq 的证明搜索特性不擅长利用等式。
    它能做非常基本的操作，
    比如利用【自反性|Reflexivity】与【对称性|Symmetry】，
    但也仅止于此。下面是一个 [auto] 能解出的简单示例，
    它先调用 [symmetry]，然后应用假设。 *)

Lemma equality_by_auto : forall (f g : nat->Prop),
  (forall x, f x = g x) ->
  g 2 = f 2.
Proof. auto. Qed.

(** 要自动化更高级的等式推理，
    应当转而使用策略 [congruence]，
    它在本章末尾的「判定过程」一节中介绍。 *)

(* ################################################################# *)
(** * 证明搜索如何工作 *)

(* ================================================================= *)
(** ** 搜索深度 *)

(** 策略 [auto] 按如下方式工作。
    它先尝试调用 [reflexivity] 与 [assumption]。
    若其中某个调用解出了目标，任务即告完成。
    否则，[auto] 尝试应用最近引入的、
    能应用于目标而不产生错误的那条假设。
    这一应用会产生子目标。
    有两种可能的情形。
    若所产生的子目标能由对 [auto] 的递归调用解出，任务即告完成。
    否则，若这一应用产生了至少一个 [auto] 无法解出的子目标，
    则 [auto] 重新开始，尝试应用第二近引入的假设。
    它以类似方式继续下去，
    直到找到证明或没有剩下的假设可供尝试。

    清楚理解 [auto] 策略执行中涉及的
    【回溯|Backtracking】过程极其重要；
    否则它的行为可能相当令人费解。
    例如，[auto] 无法解出下面这个平凡目标。 *)

Lemma search_depth_0 :
  True /\ True /\ True /\ True /\ True /\ True.
Proof.
  auto.
Abort.

(** [auto] 解不出这个目标的原因是合取太多。
    若只有五个，[auto] 本会成功完成证明，但六个太多了。
    策略 [auto] 限制证明中可应用的引理与假设的数量，
    以确保证明搜索最终终止。
    默认的最大步数是五。
    可以指定不同的界限，例如写 [auto 6]
    来搜索至多涉及六步的证明。
    例如，[auto 6] 能解出前面的引理。
    （同样，可以调用 [eauto 6] 或 [intuition eauto 6]。）
    [auto n] 的参数 [n] 叫做【搜索深度|Search Depth】。
    策略 [auto] 只是 [auto 5] 的简写。

    [auto n] 的行为可概括如下。
    它先尝试用 [reflexivity] 与 [assumption] 解出目标。
    若失败，它尝试应用一条假设
    （或一条已注册进【提示数据库|Hint Database】的引理）。
    这一应用会产生若干子目标。
    随后对这些子目标中的每一个调用策略 [auto (n-1)]。
    若所有子目标都被解出，任务即告完成；
    否则 [auto n] 尝试应用另一条假设。

    在此过程中，[auto n] 调用 [auto (n-1)]，
    后者又可能调用 [auto (n-2)]，依此类推。
    策略 [auto 0] 只尝试 [reflexivity] 与 [assumption]，
    不尝试应用任何引理。
    总的来说，这意味着当允许的最大步数已被超过时，
    [auto] 策略停止搜索并回溯，以尝试探查其他路径。 *)

(** 下面的引理有且仅有一个恰好三步的证明。
    所以，当且仅当 [n] 大于三时，[auto n] 能证明这个目标。 *)

Lemma search_depth_1 : forall (P : nat->Prop),
  P 0 ->
  (P 0 -> P 1) ->
  (P 1 -> P 2) ->
  (P 2).
Proof.
  auto 0. (* 未找到证明 *)
  auto 1. (* 未找到证明 *)
  auto 2. (* 未找到证明 *)
  auto 3. (* 找到证明 *)
          (* 更一般地，若 [n >= 3] 则 [auto n] 能解出目标 *)
Qed.

(** 我们可以推广这个示例：
    引入一条假设，断言对所有 [k]，
    [P k] 可由 [P (k-1)] 导出，
    并保留假设 [P 0]。
    策略 [auto]（即 [auto 5]）
    能对所有小于 5 的 [k] 值导出 [P k]。
    例如，它能证明 [P 4]。 *)

Lemma search_depth_3 : forall (P : nat->Prop),
  (* 假设 H1：*) (P 0) ->
  (* 假设 H2：*) (forall k, P (k - 1) -> P k) ->
  (* 目标：    *) (P 4).
Proof. auto. Qed.

(** 然而，要证明 [P 5]，至少需要调用 [auto 6]。 *)

Lemma search_depth_4 : forall (P : nat->Prop),
  (* 假设 H1：*) (P 0) ->
  (* 假设 H2：*) (forall k, P (k - 1) -> P k) ->
  (* 目标：    *) (P 5).
Proof. auto. auto 6. Qed.

(** 因为 [auto] 只在有限深度搜索证明，
    所以存在这样的情况：
    [auto] 能证明目标 [F]，也能证明目标 [F']，
    却无法证明 [F /\ F']。
    在下面的示例中，
    [auto] 能证明 [P 4] 却无法证明 [P 4 /\ P 4]，
    因为分解合取消耗了一个证明步。
    要证明这个合取，需要加大搜索深度，
    至少使用 [auto 6]。 *)

Lemma search_depth_5 : forall (P : nat->Prop),
  (* 假设 H1：*) (P 0) ->
  (* 假设 H2：*) (forall k, P (k - 1) -> P k) ->
  (* 目标：    *) (P 4 /\ P 4).
Proof. auto. auto 6. Qed.

(* ================================================================= *)
(** ** 回溯 *)

(** 在上一节中，我们考虑的证明里
    每一步都只有一条 [auto] 能应用的假设。
    一般而言，[auto] 在每一步都可能有多个选择。
    [auto] 的策略是尝试所有可能
    （用【深度优先搜索|Depth-First Search】进行探查）。

    为说明自动化如何工作，我们给前面的示例
    再加上一条假设，断言 [P k] 也可由 [P (k + 1)] 导出。
    添加这条假设为 [auto] 在每一步
    提供了一个新的可考虑选项。

    有两条特殊命令 [info_auto] 与 [info_eauto]，
    可用来查看 [auto] 用哪些策略解出目标。
    还有更详细的命令 [debug auto] 与 [debug eauto]，
    可用来跟踪证明搜索期间考虑过的所有步骤。 *)

Lemma working_of_auto_1 : forall (P : nat->Prop),
  (* 假设 H1：*) (P 0) ->
  (* 假设 H2：*) (forall k, P (k - 1) -> P k) ->
  (* 假设 H3：*) (forall k, P (k + 1) -> P k) ->
  (* 目标：    *) (P 2).
(* 在下行去掉 "debug" 的注释即可查看调试跟踪：*)
Proof. intros P H1 H2 H3. (* debug *) auto. Qed.

(** [debug eauto] 产生的输出信息如下。

  1 depth=5
  1.1 depth=4 simple apply H2
  1.1.1 depth=3 simple apply H2
  1.1.1.1 depth=3 exact H1

    其中的深度表示调用 [eauto n] 时所用的 [n] 值。
    信息中显示的策略表明，
    [eauto] 首先尝试做的是应用 [H2]。
    应用 [H2] 的效果是把目标 [P 2] 换成目标 [P 1]。
    然后又应用了 [H2]，把目标 [P 1] 变为 [P 0]。
    此时目标恰好就是假设 [H1]。

    [eauto] 似乎相当走运，
    因为它任何时候甚至从未尝试使用假设 [H3]。
    原因是 [auto] 总是先尝试使用 [H2]。
    那么，我们交换假设 [H2] 与 [H3] 的顺序，看看会发生什么。 *)

Lemma working_of_auto_2 : forall (P : nat->Prop),
  (* 假设 H1：*) (P 0) ->
  (* 假设 H3：*) (forall k, P (k + 1) -> P k) ->
  (* 假设 H2：*) (forall k, P (k - 1) -> P k) ->
  (* 目标：    *) (P 2).
Proof. intros P H1 H3 H2. (* debug *) auto. Qed.

(** 这一次，输出信息显示证明搜索
    探查了许多可能性。若打印证明项：

      [Print working_of_auto_2.]

    我们会观察到证明项引用了 [H3]。
    因此这个证明并非最简，
    因为其实只需 [H2] 与 [H1]。

    事实证明，这个证明经过了证明义务 [P 3]，
    尽管本无必要。
    下面的树状图描述了 [eauto] 经过的所有目标。

    |5||4||3||2||1||0| -- 下表表示深度

    [P 2]
    -> [P 3]
       -> [P 4]
          -> [P 5]
             -> [P 6]
                -> [P 7]
                -> [P 5]
             -> [P 4]
                -> [P 5]
                -> [P 3]
          --> [P 3]
             -> [P 4]
                -> [P 5]
                -> [P 3]
             -> [P 2]
                -> [P 3]
                -> [P 1]
       -> [P 2]
          -> [P 3]
             -> [P 4]
                -> [P 5]
                -> [P 3]
             -> [P 2]
                -> [P 3]
                -> [P 1]
          -> [P 1]
             -> [P 2]
                -> [P 3]
                -> [P 1]
             -> [P 0]
                -> !! Done !!

    开头几行读作如下。为证明 [P 2]，[eauto 5]
    先尝试应用 [H3]，产生子目标 [P 3]。
    为解出它，[eauto 4] 又尝试应用 [H3]，
    产生目标 [P 4]。类似地，搜索经过 [P 5]、[P 6]
    与 [P 7]。到达 [P 7] 时调用了策略 [eauto 0]，
    但由于不被允许尝试应用任何引理，它失败了。
    于是我们回到目标 [P 6]，
    这次尝试应用假设 [H2]，产生子目标 [P 5]。
    这里 [eauto 0] 又无法解出这个目标。

    这个过程一再继续，
    直到回溯到 [P 3] 并连续三次应用 [H3]，
    经过 [P 2]、[P 1] 与 [P 0]。
    这棵搜索树解释了为什么 [eauto]
    得出的证明项以应用 [H3] 开头。 *)

(* ================================================================= *)
(** ** 添加提示 *)

(** 默认情况下，[auto]（与 [eauto]）
    只尝试应用出现在证明语境中的假设。
    要让 [auto] 利用先前已证的引理，
    有三种可能：或用 [auto using lemma]
    把引理作为临时提示加入；
    或在调用 [auto] 之前
    把引理作为假设加入；
    或把引理作为提示加入，
    使每次调用 [auto] 都能使用它。

    前两种可能适用于只在当前这个特殊点
    需要 [auto] 利用的引理。
    注：要把引理作为假设加入，
    可以输入 [generalize mylemma; intro]，
    或若使用 [LibTactics.v]，直接写 [lets: mylemma]。

    第三种可能适用于需要在若干引理之间
    反复利用的引理。
    把引理加为提示的语法是 [Hint Resolve mylemma]。
    例如：*)

Lemma nat_le_refl : forall (x:nat), x <= x.
Proof. apply le_n. Qed.

Local Hint Resolve nat_le_refl : core.

(** 标准库把若干引理加进了提示数据库。
    例如，刻画等式对称性的引理 [eq_sym]
    通过 [Hint Immediate eq_sym not_eq_sym: core.]
    这一行注册于模块 [Rocq.Init.Logic]。
    这里用 [Hint Immediate] 而非 [Hint Resolve]，
    是为了在利用对称性之后限制搜索深度。
    实践中，[auto] 能证明如下这样的结果。 *)

Lemma solving_by_symmetry : forall n,
  n = 5 ->
  5 = n.
Proof. info_auto. Qed.

(** 把某个归纳数据类型的全部构造子
    加为提示的便利简写是命令
    [Hint Constructors mydatatype]。

    警告：某些引理，
    例如传递性结果，
    不应加为提示，
    因为它们会极其严重地影响证明搜索的性能。
    这一问题的描述以及针对传递性引理的
    通用应对方法见后文。 *)

(* ================================================================= *)
(** ** 在策略中集成自动化 *)

(** 库「LibTactics」引入了一个便利特性，
    可在调用某策略之后调用自动化。
    简言之，只需在策略名后加上星号（[*]）。
    例如，[apply* H] 等价于 [apply H; auto_star]，
    其中 [auto_star] 是可按需定义的策略。

    决定星号含义的 [auto_star] 的定义
    可随时修改。只需写：

       Ltac auto_star ::= a_new_definition.

    注意这里用 [::=] 而非 [:=]，
    表示该策略被重新绑定到新定义。
    默认定义如下。 *)

Ltac auto_star ::= try solve [ jauto ].

(** 几乎所有标准 Rocq 策略以及「LibTactics」中的所有策略
    都可以带星号调用。例如，可以调用 [subst*]、
    [destruct* H]、[inverts* H]、[lets* I: H x]、
    [specializes* H x] 等等……
    有两个值得注意的例外。
    策略 [auto*] 只是策略 [auto_star] 的另一个名字。
    而策略 [apply* H] 调用 [eapply H]
    （必要时用更强大的 [applys H]），
    然后调用 [auto_star]。
    注意没有 [eapply* H] 策略，请改用 [apply* H]。 *)

(** 在大型开发中，使用两档自动化会很方便。
    典型做法是用一个快策略（如 [auto]）
    和一个较慢但更强大的策略（如 [jauto]）。
    为让这两档自动化平稳共存，
    [LibTactics.v] 还定义了策略的「波浪号」版本，
    如 [apply~ H]、[destruct~ H]、[subst~]、[auto~] 等等。
    波浪号的含义由策略 [auto_tilde] 描述，
    其默认实现是 [auto]。 *)

Ltac auto_tilde ::= auto.

(** 接下来的示例只需要 [auto_star]。 *)

(** auto_star 的另一种可能更高效的版本如下：

    Ltac auto_star ::= try solve [ eassumption | auto | jauto ].

    按上述定义，[auto_star] 先尝试用假设解出目标；
    若失败，则尝试用 [auto]；
    若仍失败，则调用 [jauto]。
    尽管 [jauto] 严格强于 [eassumption] 与 [auto]，
    先调用这两个策略仍有意义，
    因为它们成功时节省大量时间，
    而它们无法证明目标时失败得也非常快。

*)

(* ################################################################# *)
(** * 使用自动化的示例证明 *)

(** 我们来看如何在《软件基础》课程的主定理上
    实践证明搜索，特别是证明【确定性|Determinism】、
    【保持性|Preservation】与【进展性|Progress】之类的结果。 *)

(* ================================================================= *)
(** ** 确定性 *)

Module DeterministicImp.
  Import Imp.
(** 回顾下面给出的 IMP 语言确定性引理的原始证明。 *)

Theorem ceval_deterministic: forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2.
  induction E1; intros st2 E2; inversion E2; subst.
  - (* E_Skip *) reflexivity.
  - (* E_Asgn *) reflexivity.
  - (* E_Seq *)
    assert (st' = st'0) as EQ1.
    { (* 断言的证明 *) apply IHE1_1; assumption. }
    subst st'0.
    apply IHE1_2. assumption.
  (* E_IfTrue *)
  - (* b1 求值为真 *)
    apply IHE1. assumption.
  - (* b1 求值为假（矛盾） *)
    rewrite H in H5. inversion H5.
  (* E_IfFalse *)
  - (* b1 求值为真（矛盾） *)
    rewrite H in H5. inversion H5.
  - (* b1 求值为假 *)
      apply IHE1. assumption.
  (* E_WhileFalse *)
  - (* b1 求值为真 *)
    reflexivity.
  - (* b1 求值为假（矛盾） *)
    rewrite H in H2. inversion H2.
  (* E_WhileTrue *)
  - (* b1 求值为真（矛盾） *)
    rewrite H in H4. inversion H4.
  - (* b1 求值为假 *)
    assert (st' = st'0) as EQ1.
    { (* 断言的证明 *) apply IHE1_1; assumption. }
    subst st'0.
    apply IHE1_2. assumption.
Qed.

(** 习题：尽可能用 [auto] 改写这个证明。
    （解法用了 9 次 [auto]。） *)

Theorem ceval_deterministic': forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

(** 事实上，使用自动化不只是
    用 [auto] 代替一两个别的策略那么简单。
    使用自动化意味着重新思考策略序列的组织方式，
    以尽量减少编写和维护证明的工作量。
    使用 [LibTactics.v] 中的策略能让这一过程更轻松。
    所以，在设法优化自动化的用法之前，
    我们先改写确定性的证明：
      - 用 [introv H] 代替 [intros x H]；
      - 用 [gen x] 代替 [generalize dependent x]；
      - 用 [inverts H] 代替 [inversion H; subst]；
      - 用 [tryfalse] 处理矛盾，并去掉那些
        使 [beval st b1 = true] 与 [beval st b1 = false]
        同时出现在语境中的情形。 *)

Theorem ceval_deterministic'': forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  introv E1 E2. gen st2.
  induction E1; intros; inverts E2; tryfalse.
  - auto.
  - auto.
  - assert (st' = st'0). auto. subst. auto.
  - auto.
  - auto.
  - auto.
  - assert (st' = st'0). auto. subst. auto.
Qed.

(** 要得到漂亮干净的证明脚本，
    必须去掉 [assert (st' = st'0)] 这样的调用。
    这类策略调用不好。它引用了名字自动生成的某些变量，
    因而往往非常脆弱。
    策略 [assert (st' = st'0)]
    用来断言我们想从归纳假设导出的结论。
    所以，与其显式陈述这个结论，
    我们打算让 Rocq 去实例化归纳假设，
    并用自动化弄清如何实例化。
    [LibTactics.v] 中描述的策略 [forwards]
    正是为实例化事实提供帮助的。
    那么，看看它在我们的示例中表现如何。 *)

Theorem ceval_deterministic''': forall c st st1 st2,
  st =[ c ]=> st1 ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  (* 我们重放到 [assert] 策略为止。 *)
  introv E1 E2. gen st2.
  induction E1; intros; inverts E2; tryfalse.
  - auto.
  - auto.
  (* 我们复制目标以便比较不同的证明。 *)
  - dup 4.

  (* 旧证明：*)
  + assert (st' = st'0). apply IHE1_1. apply H1.
    (* 产生 [H: st' = st'0]。*) skip.

  (* 新证明，不带自动化：*)
  + forwards: IHE1_1. apply H1.
    (* 产生 [H: st' = st'0]。*) skip.

  (* 新证明，带自动化：*)
  + forwards: IHE1_1. eauto.
    (* 产生 [H: st' = st'0]。*) skip.

  (* 新证明，带集成的自动化：*)
  + forwards*: IHE1_1.
    (* 产生 [H: st' = st'0]。*) skip.

Abort.

(** 要润色证明脚本，还剩下用星号
    把对 [auto] 的调用统一起来这一步。
    于是确定性的证明可以改写成仅仅 4 行，
    共不超过 10 个策略。 *)

Theorem ceval_deterministic'''': forall c st st1 st2,
  st =[ c ]=> st1  ->
  st =[ c ]=> st2 ->
  st1 = st2.
Proof.
  introv E1 E2. gen st2.
  induction E1; intros; inverts* E2; tryfalse.
  - forwards*: IHE1_1. subst*.
  - forwards*: IHE1_1. subst*.
Qed.

End DeterministicImp.

(* ================================================================= *)
(** ** STLC 的保持性 *)

(** 为探查如何自动化 [preservation] 引理的证明，
    我们先导入陈述该引理所需的定义。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From PLF Require StlcProp.
Module PreservationProgressStlc.
Import Stlc.
Import StlcProp.
Import STLC.
Import STLCProp.

(** 考虑下面给出的 STLC 保持性的证明。
    这个证明已经通过三点机制用上了 [eauto]。 *)

Theorem preservation : forall t t' T,
  <{ empty |-- t \in T }> ->
  t --> t'  ->
  <{ empty |-- t' \in T }>.
Proof with eauto.
  intros t t' T HT. generalize dependent t'.
  remember empty as Gamma.
  induction HT;
       intros t' HE; subst;
       try solve [inversion HE; subst; auto].
  - (* T_App *)
    inversion HE; subst...
    (* 大多数情形由归纳立即得到，[eauto] 会处理它们 *)
    + (* ST_AppAbs *)
      apply substitution_preserves_typing with T2...
      inversion HT1...
Qed.

(** 习题：用 [LibTactics] 的策略改写这个证明，
    并用星号记法而非三点记法调用自动化。
    更准确地说，使用策略 [inverts*] 与 [applys*]，
    以便在调用 [inverts] 或 [applys] 之后调用 [auto*]。 *)

Theorem preservation' : forall t t' T,
  <{ empty |-- t \in T }>  ->
  t --> t'  ->
  <{ empty |-- t' \in T }>.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

(* ================================================================= *)
(** ** STLC 的进展性 *)

(** 考虑进展定理的证明。 *)

Theorem progress : forall t T,
  <{ empty |-- t \in T }> ->
  value t \/ exists t', t --> t'.
Proof with eauto.
  intros t T Ht.
  remember empty as Gamma.
  induction Ht; subst Gamma; auto.
  (* auto 解出 t 为值的全部三种情形 *)
  - (* T_Var *)
    (* 矛盾：变量不能在空语境中定型 *)
    discriminate H.

  - (* T_App *)
    (* [t] = [t1 t2]。按 [t1] 是值还是能步进分情形讨论…… *)
    right. destruct IHHt1...
    + (* t1 是值 *)
      destruct IHHt2...
      * (* t2 也是值 *)
        eapply canonical_forms_fun in Ht1; [|assumption].
        destruct Ht1 as [x [t0 H1]]. subst.
        exists (<{ [x:=t2]t0 }>)...
      * (* t2 能步进 *)
        destruct H0 as [t2' Hstp]. exists (<{t1 t2'}>)...

    + (* t1 能步进 *)
      destruct H as [t1' Hstp]. exists (<{t1' t2}>)...

  - (* T_If *)
    right. destruct IHHt1...

    + (* t1 是值 *)
      destruct (canonical_forms_bool t1); subst; eauto.

    + (* t1 也能步进 *)
      destruct H as [t1' Hstp]. exists <{if t1' then t2 else t3}>...
Qed.

(** 习题：优化上面的证明。
    提示：使用 [destruct*] 与 [inverts*]。
    解法只需 10 个短行。 *)

Theorem progress' : forall t T,
  <{ empty |-- t \in T }> ->
  value t \/ exists t', t --> t'.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

End PreservationProgressStlc.

(* ================================================================= *)
(** ** 大步与小步 *)

From PLF Require Import Smallstep.
From Stdlib Require Import Program.
Module Semantics.

(** 考虑把小步归约判断
    与大步归约判断联系起来的证明。 *)

Theorem multistep__eval : forall t v,
  normal_form_of step t v -> exists n, v = C n /\ t ==> n.
Proof.
  intros t v Hnorm.
  unfold normal_form_of in Hnorm.
  inversion Hnorm as [Hs Hnf]; clear Hnorm.
  rewrite nf_same_as_value in Hnf. inversion Hnf. clear Hnf.
  exists n. split. reflexivity.
  induction Hs; subst.
  - (* multi_refl *)
    apply E_C.
  - (* multi_step *)
    eapply step__eval. eassumption. apply IHHs. reflexivity.
Qed.

(** 我们的目标是优化上面的证明。
    通常把归纳孤立成单独的引理会更容易。
    所以，我们先证明一个中间结果，
    它由归纳所施加的那个判断构成。 *)

(** 习题：使用策略 [introv]、[induction] 与 [subst]
    以及 [apply*] 证明下面的结果。
    解法只需 3 个短行。 *)

Theorem multistep_eval_ind : forall t v,
  t -->* v -> forall n, C n = v -> t ==> n.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

(** 习题：用上面的引理简化结果 [multistep__eval] 的证明。
    你应当使用策略 [introv]、[inverts]、[split*] 与 [apply*]。
    解法只需 2 行。 *)

Theorem multistep__eval' : forall t v,
  normal_form_of step t v -> exists n, v = C n /\ t ==> n.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

(** 若我们试图把两个证明合成一个，很可能会失败，
    因为 [induction] 策略有局限。
    确实，当它作用于实参未归约为变量的性质时
    （如 [t -->* (C n)]），会丢失信息。
    于是你需要使用更强大的策略
    [dependent induction]。
    （该策略只有在导入 [Program] 库之后才可用，
    我们已在上面这样做了。） *)

(** 习题：不调用引理 [multistep__eval] 来证明它，
    即通过内联 [multistep_eval_ind] 中涉及的归纳证明，
    并用策略 [dependent induction] 代替 [induction]。
    解法只需 6 行。 *)

Theorem multistep__eval'' : forall t v,
  normal_form_of step t v -> exists n, v = C n /\ t ==> n.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

End Semantics.

(* ================================================================= *)
(** ** STLCRef 的保持性 *)

From Stdlib Require Import Lia.
From PLF Require Import References.
From Stdlib Require Import Program.
Module PreservationProgressReferences.
Import STLCRef.
Hint Resolve store_weakening extends_refl : core.

(** [STLCRef] 的保持性证明见 [References] 一章。
    优化后的证明脚本短了一半以上。
    下面的材料解释如何构造这个优化的证明脚本。
    保持性定理的最终优化证明脚本见其后。 *)

Theorem preservation : forall ST t t' T st st',
  <{ empty / ST |-- t \in T }> ->
  store_well_typed ST st ->
  t / st --> t' / st' ->
  exists ST',
     extends ST' ST /\
     <{ empty / ST' |-- t' \in T }> /\
     store_well_typed ST' st'.
Proof.
  (* 原来：[Proof with eauto using store_weakening, extends_refl.]
     现在：[Proof.]，而两条引理在引理证明之前注册为提示，
     可以放在某个节（section）内以限制提示的作用域。 *)

  remember empty as Gamma.
  introv Ht. gen t'.
  induction Ht; introv HST Hstep;

  (* 原来：[subst; try solve_by_invert; inversion Hstep; subst;
            try (eauto using store_weakening, extends_refl)]
     现在：[subst Gamma; inverts Hstep; eauto.]
     我们想更精确地指明到底替换什么，
     而且不想调用慢得离谱的 [try solve_by_invert]。 *)
   subst Gamma; inverts Hstep; eauto.

  (* T_App *)
  - (* ST_AppAbs *)
  (* 原来：
      exists ST.
      inversion Ht1; subst.
      split; try split... eapply substitution_preserves_typing... *)
  (* 现在：我们用 [inverts] 代替 [inversion]，
     用 [splits] 分解合取，
     用 [applys*] 代替 [eapply...] *)
  exists ST. inverts Ht1. splits*. applys* substitution_preserves_typing.

  - (* ST_App1 *)
  (* 原来：
      eapply IHHt1 in H0...
      destruct H0 as [ST' [Hext [Hty Hsty]]].
      exists ST'... *)
  (* 现在：策略 [eapply IHHt1 in H0...] 把 [IHHt1] 应用到 [H0]。
     但 [IHHt1] 唯一能应用的对象就是 [H0]，
     所以 [eauto] 自己就能想明白这一点。
     策略 [forwards] 用来实例化 [IHHt1] 的全部实参，
     必要时产生存在性变量与子目标。 *)
  forwards: IHHt1. eauto. eauto. eauto.
  (* 此时我们需要分解 [forwards] 刚创建的假设 [H]。
     这由 [jauto] 预处理阶段的第一部分完成。 *)
  jauto_set_hyps; intros.
  (* 还剩下分解目标，这由 [jauto] 预处理阶段的第二部分完成。 *)
  jauto_set_goal; intros.
  (* 由此产生的所有子目标都能被 [eauto] 解出。 *)
  eauto. eauto. eauto.

  - (* ST_App2 *)
  (* 原来：
      eapply IHHt2 in H5...
      destruct H5 as [ST' [Hext [Hty Hsty]]].
      exists ST'... *)
  (* 现在：这次我们需要对 [IHHt2] 调用 [forwards]，
     并通过写 [forwards*] 立刻调用 [jauto]，
     用单个策略完成证明！ *)
  forwards*: IHHt2.

  (* 同样的技巧对许多其他子目标也有效。 *)
  - forwards*: IHHt.
  - forwards*: IHHt.
  - forwards*: IHHt1.
  - forwards*: IHHt2.
  - forwards*: IHHt1.

  - (* T_Ref *)
  + (* ST_RefValue *)
    (* 原来：
        exists (ST ++ T1::nil).
        inversion HST; subst.
        split.
        { apply extends_app. }
        split.
        { replace <{ Ref T1 }>
            with <{ Ref {store_Tlookup (length st) (ST ++ T1::nil)} }>.
          { apply T_Loc.
            rewrite <- H. rewrite length_app, add_comm. simpl. lia. }
          unfold store_Tlookup. rewrite <- H. rewrite nth_eq_last.
          reflexivity. }
        apply store_well_typed_app; assumption. *)
    (* 现在：在这个证明情形中，我们需要做反演
       却不移除假设。策略 [inverts keep] 正是为此服务。 *)
    exists (ST ++ T1::nil). inverts keep HST. splits.
    (* 第一个子目标的证明无需改动 *)
      apply extends_app.
    (* 对第二个子目标，我们用策略 [applys_eq]，
       以避免在应用 [T_loc] 之前手动 [replace]。 *)
      applys_eq T_Loc.
    (* 下一个证明情形很难润色，因为它依赖引理 [app_nth2]，
       而该引理的陈述对自动化不友好。
       我们后面会回到这个证明情形。 *)
        unfold store_Tlookup. rewrite <- H. rewrite* app_nth2.
    (* 最后，我们把 [apply ..; assumption] 换成 [apply* ..] *)
        rewrite Nat.sub_diag. simpl. reflexivity.
    (* 为论证这个不等式，无需调用 [rewrite <- H]，
       因为策略 [lia] 自己就能利用 [H]。
       于是只剩下 [length_app] 的改写和对策略 [lia] 的调用，
       外加一次 [simpl] 调用以展开 [app] 的定义。 *)
        rewrite length_app. simpl. lia.
      apply* store_well_typed_app.
  - forwards*: IHHt.

  - (* T_Deref *)
  + (* ST_DerefLoc *)
  (* 原来：
      exists ST. split; try split...
      destruct HST as [_ Hsty].
      replace T1 with (store_Tlookup l ST).
      apply Hsty...
      inversion Ht; subst... *)
  (* 现在：我们先调用 [exists ST] 与 [splits*]。 *)
  exists ST. splits*.
  (* 现在：我们用下面这段代替 [destruct HST as [_ Hsty]]。 *)
  lets [_ Hsty]: HST.
  (* 现在：然后我们用策略 [applys_eq]，
     以避免在应用 [Hsty] 之前手动 [replace]。 *)
  applys_eq* Hsty.
  (* 现在：随后我们可以用 [inverts] 代替 [inversion;subst] *)
  inverts* Ht.

  - forwards*: IHHt.

  - (* T_Assign *)
  + (* ST_Assign *)
  (* 原来：
      exists ST. split; try split...
      eapply assign_pres_store_typing...
      inversion Ht1; subst... *)
  (* 现在：只是用了更漂亮的策略 *)
  exists ST. splits*. applys* assign_pres_store_typing. inverts* Ht1.

  - forwards*: IHHt1.
  - forwards*: IHHt2.
Qed.

(** 我们回到那个难以优化的证明情形。
    难点来自 [nth_eq_last] 的陈述，
    它形如 [nth (length l) (l ++ x::nil) d = x]。
    这条引理难以利用。它的第一个实参 [length l]
    涉及一个列表 [l]，该 [l] 必须与 [l ++ x::nil]
    中出现的 [l] 完全相同。
    实践中，第一个实参往往是一个自然数 [n]，
    它可证等于 [length l]，
    却并非语法上等于 [length l]。
    让 [nth_eq_last] 易于应用有一个简单的办法：
    显式引入中间变量 [n]，
    使目标变成 [nth n (l ++ x::nil) d = x]，
    并带有一条断言 [n = length l] 的前提。 *)

Lemma nth_eq_last' : forall (A : Type) (l : list A) (x d : A) (n : nat),
  n = length l -> nth n (l ++ x::nil) d = x.
Proof. intros. subst. apply nth_eq_last. Qed.

(** 于是保持性定理中 [ref] 的证明情形
    就变得容易证明多了，
    因为 [rewrite nth_eq_last'] 现在能成功。 *)

Lemma preservation_ref : forall (st:store) (ST : store_ty) T1,
  length ST = length st ->
  <{{ Ref T1 }}> = <{{ Ref $(store_Tlookup (length st) (ST ++ T1::nil)) }}>.
Proof.
  intros. dup.

  (* 第一个证明，带显式的 [unfold] *)
  unfold store_Tlookup. rewrite* nth_eq_last'.

  (* 第二个证明，调用 [fequal] *)
  fequal. symmetry. apply* nth_eq_last'.
Qed.

(** 保持性的优化证明总结如下。 *)

Theorem preservation' : forall ST t t' T st st',
  <{ empty / ST |-- t \in T }> ->
  store_well_typed ST st ->
  t / st --> t' / st' ->
  exists ST',
     extends ST' ST /\
     <{ empty / ST' |-- t' \in T }> /\
     store_well_typed ST' st'.
Proof.
  remember empty as Gamma.
  introv Ht. gen t'.
  induction Ht; introv HST Hstep; subst Gamma; inverts Hstep; eauto.
  - exists ST. inverts Ht1. splits*. applys* substitution_preserves_typing.
  - forwards*: IHHt1.
  - forwards*: IHHt2.
  - forwards*: IHHt.
  - forwards*: IHHt.
  - forwards*: IHHt1.
  - forwards*: IHHt2.
  - forwards*: IHHt1.
  - exists (ST ++ T1::nil). inverts keep HST. splits.
    apply extends_app.
    applys_eq T_Loc.
      unfold store_Tlookup. rewrite* nth_eq_last'.
      rewrite length_app. simpl. lia.
    apply* store_well_typed_app.
  - forwards*: IHHt.
  - exists ST. splits*. lets [_ Hsty]: HST.
    applys_eq* Hsty. inverts* Ht.
  - forwards*: IHHt.
  - exists ST. splits*. applys* assign_pres_store_typing. inverts* Ht1.
  - forwards*: IHHt1.
  - forwards*: IHHt2.
Qed.

(* ================================================================= *)
(** ** STLCRef 的进展性 *)

(** [STLCRef] 的进展性证明见 [References] 一章。
    这里的优化证明脚本同样只有大约一半长。 *)

Theorem progress : forall ST t T st,
  <{ empty / ST |-- t \in T }> ->
  store_well_typed ST st ->
  (value t \/ exists t' st', t / st --> t' / st').
Proof.
  introv Ht HST. remember empty as Gamma.
  induction Ht; subst Gamma; tryfalse; try solve [left*].
  - right. destruct* IHHt1 as [K|].
    inverts K; inverts Ht1.
     destruct* IHHt2.
  - right. destruct* IHHt as [K|].
    inverts K; try solve [inverts Ht]. eauto.
  - right. destruct* IHHt as [K|].
    inverts K; try solve [inverts Ht]. eauto.
  - right. destruct* IHHt1 as [K|].
    inverts K; try solve [inverts Ht1].
     destruct* IHHt2 as [M|].
      inverts M; try solve [inverts Ht2]. eauto.
  - right. destruct* IHHt1 as [K|].
    inverts K; try solve [inverts Ht1]. destruct* n.
  - right. destruct* IHHt.
  - right. destruct* IHHt as [K|].
    inverts K; inverts Ht as M.
      inverts HST as N. rewrite* N in M.
  - right. destruct* IHHt1 as [K|].
    destruct* IHHt2.
     inverts K; inverts Ht1 as M.
     inverts HST as N. rewrite* N in M.
Qed.

End PreservationProgressReferences.

(* ================================================================= *)
(** ** 子类型 *)

From PLF Require Sub.
Module SubtypingInversion.
Import Sub.STLCSub.

(** 考虑带子类型类型系统中
    抽象的类型判断的反演引理。 *)
Lemma abs_arrow : forall x S1 s2 T1 T2,
  <{ empty |-- \x:S1,s2 \in T1->T2 }> ->
     T1 <: S1
  /\ <{ x |-> S1 |-- s2 \in T2 }>.
Proof with eauto.
  intros x S1 s2 T1 T2 Hty.
  apply typing_inversion_abs in Hty.
  destruct Hty as [S2 [Hsub Hty1]].
  apply sub_inversion_arrow in Hsub.
  destruct Hsub as [U1 [U2 [Heq [Hsub1 Hsub2]]]].
  injection Heq as Heq; subst...
Qed.

(** 习题：用 [introv]、[lets] 与 [inverts*]
    优化这个证明脚本。特别是，
    你会发现把模式 [apply K in H. destruct H as I]
    换成 [lets I: K H] 很有用。
    解法只需 3 行。 *)

Lemma abs_arrow' : forall x S1 s2 T1 T2,
  <{ empty |-- \x:S1,s2 \in T1->T2 }> ->
     T1 <: S1
  /\ <{ x |-> S1 |-- s2 \in T2 }>.
Proof.
  (* FILL IN HERE *) admit.
Admitted.

End SubtypingInversion.

(* ################################################################# *)
(** * 证明搜索的高级主题 *)

(* ================================================================= *)
(** ** 正确地陈述引理 *)

(** 由于采用深度优先策略，[eauto]
    即使存在短证明，也可能随搜索深度增加
    而指数级变慢。
    一般而言，要让证明搜索跑得合理地快，
    应避免使用大于 5 或 6 的搜索深度。
    此外，应尽量减少可应用引理的数量，
    并通常把那些其证明能有用地实例化
    存在性变量的假设放在前面。

    事实上，[eauto] 能否解出某些目标
    实际上取决于假设陈述的顺序。
    下面的示例说明了这一点，其中 [P] 是自然数的性质。
    这个性质使得：只要 [P m] 对至少一个非零的 [m] 成立，
    则对任意 [n] 都有 [P n] 成立。
    目标是证明 [P 2] 蕴含 [P 1]。
    当关于 [P] 的假设陈述为
    [forall n m, P m -> m <> 0 -> P n] 时，[eauto] 有效。
    然而，对于 [forall n m, m <> 0 -> P m -> P n]，
    策略 [eauto] 失败。 *)

Lemma order_matters_1 : forall (P : nat->Prop),
  (forall n m, P m -> m <> 0 -> P n) ->
  P 5 ->
  P 1.
Proof.
  eauto. (* 成功 *)
  (* 证明：[intros P H K. eapply H. apply K. auto.] *)
Qed.

Lemma order_matters_2 : forall (P : nat->Prop),
  (forall n m, m <> 0 -> P m -> P n) ->
  P 5 ->
  P 1.
Proof.
  eauto. (* 失败 *)

  (* 为理解原因，我们重放前面的证明 *)
  intros P H K.
  eapply H.
  (* [eapply] 的应用留下了两个子目标，
     [?X <> 0] 与 [P ?X]，其中 [?X] 是存在性变量。 *)
  (* 对 [eauto] 来说解出第一个子目标很容易：
     只需把 [?X] 实例化为值 [1]，
     它是满足 [?X <> 0] 的最简单的值。 *)
  eauto.
  (* 但这样第二个目标就变成 [P 1]，正是我们的出发点。
     所以 [eauto] 在这里卡住了。 *)
Abort.

(** 很重要的一点是理解：
    假设 [forall n m, P m -> m <> 0 -> P n]
    对 eauto 友好，
    而 [forall n m, m <> 0 -> P m -> P n] 则完全不友好。
    猜测一个使 [P m] 成立的 [m] 值，
    再检查 [m <> 0] 成立，效果很好，
    因为使 [P m] 成立的 [m] 值很少，
    所以 [eauto] 很可能得出正确的那一个。
    另一方面，猜测一个使 [m <> 0] 的 [m] 值，
    再检查 [P m] 成立，效果就不好，
    因为满足 [m <> 0] 却不满足 [P m] 的 [m] 值很多。 *)

(* ================================================================= *)
(** ** 证明搜索期间的定义展开 *)

(** 在形式化开发中通常鼓励使用中间定义，
    因为它们往往带来更简洁、更易读的陈述。
    然而，定义会让证明的自动化稍难一些。
    问题在于，证明搜索机制
    并不显然知道何时需要展开定义。
    注意，一种在调用证明搜索之前
    展开所有定义的朴素策略无法扩展到大型证明，
    所以我们避免它。
    本节介绍若干技巧，
    以避免在调用证明搜索之前手动展开定义。 *)

(** 为说明定义的处理，
    设 [P] 是自然数上的抽象性质，
    设 [myFact] 是这样一个定义：
    它表示命题 [P x] 对任何小于等于 3 的 [x] 成立。 *)

Axiom P : nat -> Prop.

Definition myFact := forall x, x <= 3 -> P x.

(** 在假设 [P x] 对任何 [x] 成立的条件下
    证明 [myFact] 应当是平凡的。
    然而，除非我们显式展开 [myFact] 的定义，
    否则 [auto] 无法证明它。 *)

Lemma demo_hint_unfold_goal_1 :
  (forall x, P x) ->
  myFact.
Proof.
  auto.                (* 证明搜索不知道该做什么， *)
  unfold myFact. auto. (* 除非我们展开该定义。 *)
Qed.

(** 要自动化出现在证明义务中的定义的展开，
    可以用命令 [Hint Unfold myFact] 告诉 Rocq：
    当 [myFact] 出现在目标中时，
    应当总是尝试展开 [myFact]。 *)

Hint Unfold myFact : core.

(** 这一次，自动化能看穿 [myFact] 的定义。 *)

Lemma demo_hint_unfold_goal_2 :
  (forall x, P x) ->
  myFact.
Proof. auto. Qed.

(** 然而，[Hint Unfold] 机制
    只对展开出现在目标中的定义有效。
    一般而言，证明搜索不展开语境中的定义。
    例如，假设我们想在假设 [True -> myFact] 下
    证明 [P 3] 成立。 *)

Lemma demo_hint_unfold_context_1 :
  (True -> myFact) ->
  P 3.
Proof.
  intros.
  auto.                      (* 失败 *)
  unfold myFact in *. auto.  (* 成功 *)
Qed.

(** 前面的规则其实有一个例外：
    若假设能直接应用于当前目标，
    则假设中出现的常量会被自动展开。
    例如，[auto] 能证明 [myFact -> P 3]，
    如下所示。 *)

Lemma demo_hint_unfold_context_2 :
  myFact ->
  P 3.
Proof. auto. Qed.

(* ================================================================= *)
(** ** 证明荒谬目标的自动化 *)

(** 本节我们将看到，
    结论为否定的引理通常不适合作为提示；
而结论为 [False] 的引理可以是有用的提示，
    但这样的引理太多会让证明搜索低效。
    我们还将看到针对这一效率问题的实用应对方法。 *)

(** 考虑下面的引理，它断言小于等于 3 的数
    不大于 3。 *)

Parameter le_not_gt : forall x,
  (x <= 3) ->
  ~ (x > 3).

(** 等价地，也可以说大于 3 的数
    不小于等于 3。 *)

Parameter gt_not_le : forall x,
  (x > 3) ->
  ~ (x <= 3).

(** 事实上，这两个陈述都等价于第三个陈述，
    即 [x <= 3] 与 [x > 3] 是矛盾的，
    意思是它们蕴含 [False]。 *)

Parameter le_gt_false : forall x,
  (x <= 3) ->
  (x > 3) ->
  False.

(** 下面的考察旨在弄清三个陈述中
    哪一个对证明自动化最方便。
    下面的材料包在一个 [Section] 之中，
    以限制我们所添加提示的作用域。
    换言之，节结束之后，
    节内添加的提示将不再活跃。 *)

Section DemoAbsurd1.

(** 我们试着把第一条引理 [le_not_gt] 加为提示，
    看能否证明命题 [exists x, x <= 3 /\ x > 3]
    是荒谬的。 *)

Hint Resolve le_not_gt : core.

Lemma demo_auto_absurd_1 :
  (exists x, x <= 3 /\ x > 3) ->
  False.
Proof.
  intros. jauto_set. (* 分解该假设 *)
  (* debug *) eauto. (* 看不出 [le_not_gt] 可用 *)
  eapply le_not_gt. eauto. eauto.
Qed.

(** 引理 [gt_not_le] 与 [le_not_gt] 对称，
    所以不会更好。
    第三条引理 [le_gt_false] 是更有用的提示，
    因为它的结论是 [False]，
    所以当当前目标为 [False] 时，
    证明搜索会尝试应用它。 *)

Hint Resolve le_gt_false : core.

Lemma demo_auto_absurd_2 :
  (exists x, x <= 3 /\ x > 3) ->
  False.
Proof.
  dup.

  (* 详细版本：*)
  intros. jauto_set. (* debug *) eauto.

  (* 简短版本：*)
  jauto.
Qed.

(** 总之，形如 [H1 -> H2 -> False] 的引理
    比 [H1 -> ~ H2] 有效得多，
    尽管在否定符号 [~] 的定义之下
    两个陈述是等价的。 *)

(** 话虽如此，把结论为 [False] 的引理
    加为提示时应当小心。
    原因是每当到达目标 [False] 时，
    证明搜索机制在应用合适的那条提示之前，
    可能会尝试所有结论为 [False] 的提示。 *)

End DemoAbsurd1.

(** 把结论为 [False] 的引理加为提示，
    在局部可以是非常有效的办法。
    然而，这一做法无法扩展到全局提示。
    对大多数实际应用而言，
    更合理的做法是给出
    用于导出矛盾的引理的名字。
    [LibTactics] 提供的策略 [false H] 正为此服务：
    [false H] 把目标替换为 [False] 并调用 [eapply H]。
    它的行为描述如下。
    注意 [le_not_gt]、[gt_not_le] 与 [le_gt_false]
    这三个陈述中的任何一个都可以使用。 *)

Lemma demo_false : forall x,
  (x <= 3) ->
  (x > 3) ->
  4 = 5.
Proof.
  intros. dup 4.

  (* 一个失败的证明：*)
  - false. eapply le_gt_false.
    + auto. (* 这里 [auto] 不是用 [H] 而是用引理
             [le_refl : forall x, x <= x] 证明 [?x <= 3]。 *)
    (* 第二个子目标变成 [3 > 3]，它不可证。 *)
    + skip.

  (* 一个正确的证明：*)
  - false. eapply le_gt_false.
    + eauto. (* 这里 [eauto] 如预期那样用 [H] 证明 [?x <= 3] *)
    + eauto. (* 于是第二个子目标变成 [x > 3] *)

  (* 用 [false] 的同一个证明：*)
  - false le_gt_false. eauto. eauto.

  (* 引理 [le_not_gt] 与 [gt_not_le] 同样有效 *)
  - false le_not_gt. eauto. eauto.

Abort.

(** 在上面的示例中，[false le_gt_false; eauto] 能证明目标，
    而 [false le_gt_false; auto] 不能，
    因为 [auto] 无法正确实例化存在性变量。
    注意 [false* le_gt_false] 也不行，
    因为星号会先尝试调用 [auto]。
    所以完成这个证明有两种办法：
    或调用 [false le_gt_false; eauto]，
    或调用 [false* (le_gt_false 3)]。 *)

(* ================================================================= *)
(** ** 传递性引理的自动化 *)

(** 有些引理绝不能加为提示，
    因为它们会极其严重地拖慢证明搜索。
    典型示例是传递性结果。
    本节描述这个问题并给出通用的应对方法。

    考虑一个【子类型|Subtyping】关系，写作 [subtype S T]，
    它关联类型 [typ] 的两个对象 [S] 与 [T]。
    假定该关系已证为自反且传递的。
    相应的引理叫 [subtype_refl] 与 [subtype_trans]。 *)

Parameter typ : Type.

Parameter subtype : typ -> typ -> Prop.

Parameter subtype_refl : forall T,
  subtype T T.

Parameter subtype_trans : forall S T U,
  subtype S T -> subtype T U -> subtype S U.

(** 把自反性加为提示通常是好主意，
    所以我们把子类型的自反性加为提示。 *)

Hint Resolve subtype_refl : core.

(** 把传递性加为提示通常是坏主意。
    为理解原因，我们把它加为提示，看看会发生什么。
    因为提示一旦加入就无法移除，
    我们将打开一个「节」，
    把传递性提示的作用域限制在该节内。 *)

Section HintsTransitivity.

Hint Resolve subtype_trans : core.

(** 现在考虑目标 [forall S T, subtype S T]，
    它显然无望被解出。我们对这个目标调用 [eauto]。 *)

Lemma transitivity_bad_hint_1 : forall S T,
  subtype S T.
Proof.
  intros. (* debug *) eauto. (* 考察了 106 次应用…… *)
Abort.

(** 注意，节关闭之后，
    提示 [subtype_trans] 不再活跃。 *)

End HintsTransitivity.

(** 在前面的示例中，证明搜索花了大量时间
    以各种可能的方式尝试应用传递性与自反性。
    其过程可概括如下。
    第一个目标是 [subtype S T]。
    由于自反性用不上，[eauto] 调用传递性，
    它产生两个子目标 [subtype S ?X] 与 [subtype ?X T]。
    解出第一个子目标 [subtype S ?X] 很直接，
    只需应用自反性。
    这把 [?X] 归一为 [S]。
    于是第二个子目标 [subtype ?X T]
    变成 [subtype S T]，正是我们的出发点……

    传递性引理的问题在于，
    它可应用于任何以子类型关系为结论的目标。
    因此，[eauto] 会一直尝试应用它，
    即使这样做对解出目标通常毫无帮助。
    所以，绝不要把传递性引理
    加为证明搜索的提示。 *)

(** 有一个通用的应对方法，
    让自动化既能利用传递性引理又不牺牲效率。
    这个方法依赖一个叫「外部提示」的强大机制。
    该机制允许手动描述在证明搜索期间
    何时应当尝试某条特定引理。

    对子类型传递性的情形，
    我们要告诉 Rocq：
    只有当证明语境已含有形如 [subtype S T]
    或形如 [subtype T U] 的假设时，
    才对形如 [subtype S U] 的目标
    尝试应用传递性引理。
    换言之，只有当有证据表明这次应用可能有帮助时，
    我们才应用传递性引理。
    要建立这个【外部提示|External Hint】，
    必须写下面这样。 *)

Hint Extern 1 (subtype ?S ?U) =>
  match goal with
  | H: subtype S ?T |- _ => apply (@subtype_trans S T U)
  | H: subtype ?T U |- _ => apply (@subtype_trans S T U)
  end : core.

(** 这个提示声明可按如下方式理解。
    - 「Hint Extern」引入该提示。
    - 数字「1」对应证明搜索的优先级。
      实践中用什么优先级并不太要紧。
    - 模式 [subtype ?S ?U] 描述该模式
      应当作用于哪类目标。
      问号用来表示变量 [?S] 与 [?U]
      应当在提示描述的其余部分绑定到某个值。
    - 构造 [match goal with ... end]
      尝试在目标中、或在证明语境中、或两者之中识别模式。
    - 第一个模式是 [H: subtype S ?T |- _]。
      它表示语境中应当含有一条类型为 [subtype S ?T]
      的假设 [H]。其中 [S] 必须与目标中的相同，
      而 [?T] 可以是任何值。
    - [H: subtype S ?T |- _] 末尾的符号 [|- _]
      表示我们不对证明义务的外形施加更多条件。
    - 其后跟着的分支 [=> apply (@subtype_trans S T U)]
      表示：若目标形如 [subtype S U]，
      并且存在形如 [subtype S T] 的假设，
      则应当尝试应用在实参 [S]、[T] 与 [U]
      上实例化的传递性引理。
      （注：只有在启用「隐式参数」特性时，
      [subtype_trans] 前面的 [@] 才真正需要。）
    - 另一个分支对应形如 [H: subtype ?T U]
      的假设，是对称的。

    注：同一个外部提示可用于任何其他传递关系，
    只需把 [subtype] 改名为那个关系的名字。 *)

(** 下面看一个说明该提示如何工作的示例。 *)

Lemma transitivity_workaround_1 : forall T1 T2 T3 T4,
  subtype T1 T2 ->
  subtype T2 T3 ->
  subtype T3 T4 ->
  subtype T1 T4.
Proof.
  intros. (* debug *) eauto. (* 跟踪显示外部提示被使用 *)
Qed.

(** 我们还可以检查新的外部提示
    没有复杂度爆炸的问题。 *)

Lemma transitivity_workaround_2 : forall S T,
  subtype S T.
Proof.
  intros. (* debug *) eauto. (* 考察了 0 次应用 *)
Abort.

(* ################################################################# *)
(** * 判定过程 *)

(** 判定过程能解出陈述具有某种特定形式的证明义务。
    本节描述三个有用的判定过程。
    策略 [lia] 处理涉及算术与【不等式|Inequality】的目标，
    但不处理一般乘法。
    策略 [ring] 处理涉及算术（含乘法）的目标，
    但不支持不等式。
    策略 [congruence] 能利用证明语境中已有的等式
    来证明等式与不等式。 *)

(* ================================================================= *)
(** ** Lia *)

(** 策略 [lia] 支持自然数（类型 [nat]）
    以及整数（类型 [Z]，通过包含模块 [ZArith] 获得）。
    它支持加法、减法、等式与不等式。
    使用 [lia] 之前需要导入模块 [Lia]，如下。 *)

From Stdlib Require Import Lia.

(** 下面是一例。设 [x] 与 [y] 是两个自然数
    （它们不能为负）。假定 [y] 小于 4，
    假定 [x+x+1] 小于 [y]，
    并假定 [x] 非零。
    那么 [x] 必定等于 1。 *)

Lemma lia_demo_1 : forall (x y : nat),
  (y <= 4) ->
  (x + x + 1 <= y) ->
  (x <> 0) ->
  (x = 1).
Proof. intros. lia. Qed.

(** 另一个示例：若 [z] 是 [x] 与 [y] 的平均值，
    且 [x] 与 [y] 之差至多为 [4]，
    则 [x] 与 [z] 之差至多为 2。 *)

Lemma lia_demo_2 : forall (x y z : nat),
  (x + y = z + z) ->
  (x - y <= 4) ->
  (x - z <= 2).
Proof. intros. lia. Qed.

(** 若语境中的数学事实相互矛盾，
    就可以用 [lia] 证明 [False]。
    在下面的示例中，
    对值 [x] 与 [y] 的约束无法同时全部满足。 *)

Lemma lia_demo_3 : forall (x y : nat),
  (x + 5 <= y) ->
  (y - x < 3) ->
  False.
Proof. intros. lia. Qed.

(** 注：只有当 [lia] 目标的结论可归约为 [False] 时，
    它才能用矛盾来证明目标。
    当结论是任意命题 [P] 时，策略 [lia] 总是失败，
    尽管 [False] 蕴含任何命题 [P]
    （由 [ex_falso_quodlibet]）。 *)

Lemma lia_demo_4 : forall (x y : nat) (P : Prop),
  (x + 5 <= y) ->
  (y - x < 3) ->
  P.
Proof.
  intros.
  (* 策略 [lia] 能解出非算术目标，
     只要它能从算术假设导出矛盾 *)
  lia.
Qed.

(* ================================================================= *)
(** ** Ring *)

(** 与 [lia] 相比，策略 [ring] 增加了对乘法的支持，
    但它放弃了在不等式上推理的能力。
    此外，它只支持整数（类型 [Z]）而不支持自然数（类型 [nat]）。
    下面是一个展示如何使用 [ring] 的示例。 *)

From Stdlib Require Import ZArith.
Module RingDemo.
  Open Scope Z_scope.
  (* 算术符号现在按 [Z] 解释 *)

Lemma ring_demo : forall (x y z : Z),
    x * (y + z) - z * 3 * x
  = x * y - 2 * x * z.
Proof. intros. ring. Qed.

End RingDemo.

(* ================================================================= *)
(** ** Congruence *)

(** 策略 [congruence] 能利用证明语境中的等式，
    自动执行确立目标所需的改写操作。
    它比策略 [subst] 略强，
    后者只能处理形如 [x = e] 的等式，
    其中 [x] 是变量，[e] 是表达式。 *)

Lemma congruence_demo_1 :
   forall (f : nat->nat->nat) (g h : nat->nat) (x y z : nat),
   f (g x) (g y) = z ->
   2 = g x ->
   g y = h z ->
   f 2 (h z) = z.
Proof. intros. congruence. Qed.

(** 此外，[congruence] 能利用全称量化的等式，
    例如 [forall a, g a = h a]。 *)

Lemma congruence_demo_2 :
   forall (f : nat->nat->nat) (g h : nat->nat) (x y z : nat),
   (forall a, g a = h a) ->
   f (g x) (g y) = z ->
   g x = 2 ->
   f 2 (h y) = z.
Proof. congruence. Qed.

(** 接下来是一个 [congruence] 非常有用的示例。 *)

Lemma congruence_demo_4 : forall (f g : nat->nat),
  (forall a, f a = g a) ->
  f (g (g 2)) = g (f (f 2)).
Proof. congruence. Qed.

(** 若目标蕴含一条与证明语境中已有不等式
    矛盾的等式，
    策略 [congruence] 能证明矛盾。 *)

Lemma congruence_demo_3 :
   forall (f g h : nat->nat) (x : nat),
   (forall a, f a = h a) ->
   g x = f x ->
   g x <> h x ->
   False.
Proof. congruence. Qed.

(** [congruence] 的优势之一是它是非常快的策略。
    所以，凡它可能有帮助之处，
    都应当毫不犹豫地调用它。 *)

(* ################################################################# *)
(** * 小结 *)

(** 我们总结一下可用的主要自动化策略。

    - [auto] 自动应用 [reflexivity]、[assumption] 与 [apply]。

    - [eauto] 还会尝试 [eapply]，
特别是能实例化结论中的存在量化。

    - [info_auto]、[info_eauto]、[debug auto] 与 [debug eauto]
      可用来获取关于证明搜索过程的细节。

    - [iauto] 为 [eauto] 增加了对否定、合取与析取的支持。
      然而，它对析取的支持可能使其指数级变慢。

    - [jauto] 为 [eauto] 增加了对否定、合取
      以及假设开头的存在量化的支持。

    - [congruence] 有助于关于等式与不等式的推理。

    - [lia] 证明带等式与不等式的算术目标，
      但不支持乘法。

    - [ring] 证明带乘法的算术目标，
      但不支持不等式。

    要恰当地建立自动化，请记住下面几条经验法则：

    - 自动化讲求平衡：自动化太少，
      证明在改动之下就不够稳健；
      自动化太多，证明损坏时就很难修复。

    - 若一条引理不是目标导向的
      （即它的某些变量不出现在其结论中），
      则前提的排序应当使得：
      证明第一个前提能最大化正确实例化
      那些不出现在结论中的变量的机会。

    - 结论为 [False] 的引理
      只应作为局部提示加入，
      即作为当前节内的提示。

    - 传递性引理绝不应考虑作为提示；
      若传递性推理的自动化确有必要，
      需要建立一个 [Extern Hint]。

    - 定义通常需要配上 [Hint Unfold]。

    掌握自动化这门黑色艺术无疑需要一些投入，
    但这笔投入会很快得到回报。 *)

(* 2026-11-26 15:07 *)
