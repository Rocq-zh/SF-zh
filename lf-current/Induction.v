(** * Induction: 归纳证明 *)

(* ################################################################# *)
(** * 单独编译 *)

(** 在开始本章之前，我们需要把上一章中所有的定义都导入进来： *)

From LF Require Export Basics.

(** 要让这个 [Require] 命令工作，Rocq 必须能够找到上一章
    （[Basics.v]）编译后的版本。这个编译后的版本称为 [Basics.vo]，
    类似于由 [.java] 源文件编译出的 [.class] 文件，
    以及由 [.c] 文件编译出的 [.o] 文件。

    要编译 [Basics.v] 并得到 [Basics.vo]，请先确保文件 [Basics.v]、
    [Induction.v] 和 [_CoqProject] 都在当前目录下。

    [_CoqProject] 文件应当只包含下面这一行内容：

      -Q . LF

    这会把当前目录（即包含 [Basics.v]、[Induction.v] 等文件的「.」目录）
    映射到前缀（即「【逻辑目录|Logical Directory】」）「LF」。
    Proof General、CoqIDE 和 VSRocq 会自动读取 [_CoqProject]，
    从而知道该到哪里去找库 [LF.Basics] 对应的 [Basics.vo] 文件。

    文件就位之后，可以从 IDE 构建 [Basics.vo]，也可以从命令行构建。
    先看 IDE 中的做法……

     - 在 Proof General 中：通过将 Emacs 变量 [coq-compile-before-require]
       设置为 [t]，可以在向 PG 提交上面的 [Require] 行时自动进行编译。
       这也可以在菜单中找到：
       「Coq」 > 「Auto Compilation」 > 「Compile Before Require」。

     - 在 CoqIDE 中：在所有平台上，你都可以打开 [Basics.v]；
       然后在「Compile」菜单中点击「Compile Buffer」。

     - 对于 VSCode 用户，打开底部的终端面板，
       然后按照下面的命令行指令操作。（如果你下载了项目设置的 .tgz 文件，
       只需运行 `make` 就可以构建所有代码。）

    要在命令行中编译 [Basics.v]……

     - 首先，用 Rocq 自带的 [rocq makefile] 工具生成 [Makefile]。
       （如果你获取的是整卷的单个归档文件，[Makefile] 应该已经存在，
       可以跳过这一步。）

         rocq makefile -f _CoqProject *.v -o Makefile

       只要在该目录下增删 Rocq 文件，都应重新运行该命令。

     - 现在运行 [make]，并指定对应的 [.vo] 文件为目标，即可编译 [Basics.v]：

         make Basics.vo

       不带参数则编译目录下的所有文件：

         make

     - 在底层，[make] 调用的是 Rocq 编译器 [rocq compile]。
       你也可以直接运行 [rocq compile]：

         rocq compile -Q . LF Basics.v

     - [make] 还会计算源文件之间的依赖，并按正确的顺序编译。
       因此通常应优先使用 [make]，而非直接运行 [rocq compile]。
       若非要手动编译，也可以随进度逐个文件编译（这倒还不算太糟）。
       例如，开始本章前先运行：

        rocq compile -Q . LF Basics.v

       本章完成后再运行：

        rocq compile -Q . LF Induction.v

       为下一章做好准备。若删掉了 .vo 文件，就按上述顺序再跑一遍。

    故障排除：

     - 上述许多做法都要求 [rocq] 可执行文件已加入环境变量 [PATH]。

     - 如果看到缺失标识符的报错，可能是因为 Rocq 的「【加载路径|Load Path】」
       没有设置正确。命令 [Print LoadPath.] 或许有助于排查此类问题。

     - 编译后面的章节时，如果看到类似信息：

        Compiled library Induction makes inconsistent assumptions over
        library Basics

       常见原因是 [Basics] 被修改并重新编译，却没有重新编译依赖它的
       [Induction]。请重新编译 [Induction]。若受影响文件太多，就全部重编
       （例如运行 [make]；若仍不行，再运行 [make clean; make]）。

     - 如果你在本书后面的内容中遇到缺失标识符的报错，可能同样是因为
       Rocq 的「加载路径」没有设置正确。[Print LoadPath.] 命令或许有助于
       解决此类问题。

       特别是，如果你看到类似以下的信息：

           Compiled library Foo makes inconsistent assumptions over
           library Bar

       请检查机器上是否装了多个 Rocq。你在终端窗口中执行的命令
       （如 [rocq compile]）所用的 Rocq 版本，可能与 Proof General
       或 CoqIDE 执行命令时所用的版本不同。

     - 再给 CoqIDE 用户提一句：若看到 [Error: Unable to locate
       library Basics]，多半是「CoqIDE 内」编译与「从命令行使用 [rocq]」
       编译不一致。这在系统上装有两个不兼容的 Rocq 时很常见
       （一个与 CoqIDE 关联，一个与终端的 [rocq] 关联）。
       此时的解决办法是只用 CoqIDE 编译（即从菜单里选「make」），
       完全避免直接使用 [rocq]。 *)

(* ################################################################# *)
(** * 归纳证明 *)

(** 只用 [reflexivity] 就能证明 [0] 是 [+] 在【左】侧的
    【单位元|Neutral Element】。但要证明它也是【右】侧的单位元…… *)

Theorem add_0_r_firsttry : forall n:nat,
  n + 0 = n.

(** ……事情就没这么简单了。仅应用 [reflexivity] 并不奏效，因为 [n + 0]
    中的 [n] 是任意未知数，所以 [+] 定义中的 [match] 无法化简。 *)

Proof.
  intros n.
  simpl. (* 什么也没做！ *)
Abort.

(** 即使用 [destruct n] 分类讨论，也前进不了多少：假定 [n = 0] 的分支
    很顺利，但在 [n = S n'] 的分支里，我们会以完全相同的方式卡住。 *)

Theorem add_0_r_secondtry : forall n:nat,
  n + 0 = n.
Proof.
  intros n. destruct n as [| n'] eqn:E.
  - (* n = 0 *)
    reflexivity. (* 虽然目前还没啥问题…… *)
  - (* n = S n' *)
    simpl.       (* ……不过我们又卡在这儿了 *)
Abort.

(** 还可以用 [destruct n'] 再往前推一点。但 [n] 可以任意大，
    若一直这样下去，永远也证不到头。 *)

(** 要证明关于数字、列表等归纳定义集合的有趣事实，
    通常需要更强的推理原理：【归纳】。

    回想【自然数的归纳法则|Principle of Induction over Natural Numbers】
    （你可能在离散数学课上学过）。若 [P(n)] 是关于自然数 [n] 的命题，
    要证明 [P] 对所有自然数 [n] 成立，可以这样推理：
         - 证明 [P(O)] 成立；
         - 证明对任意 [n']，若 [P(n')] 成立，则 [P(S n')] 也成立。
         - 由此可知 [P(n)] 对所有 [n] 成立。

    Rocq 中的步骤相同，只是出现顺序往往相反。
    我们先有「证明 [P(n)] 对所有 [n] 成立」这一目标，
    再用 [induction] 策略把它拆成两个子目标：证明 [P(O)]，
    以及证明 [P(n') -> P(S n')]。
    下面看看它对当前这个定理如何起作用…… *)

Theorem add_0_r : forall n:nat, n + 0 = n.
Proof.
  intros n. induction n as [| n' IHn'].
  - (* n = 0 *)    reflexivity.
  - (* n = S n' *) simpl. rewrite -> IHn'. reflexivity.  Qed.

(** 和 [destruct] 一样，[induction] 也接受 [as...] 子句，
    用来给子目标中引入的变量命名。这里有两个子目标，所以 [as...] 子句
    分成两部分，用竖线 [|] 隔开。（严格说来，[as...] 子句可以省略，
    Rocq 会自己取名。但实践中这并非好习惯，Rocq 自动选的名字往往令人困惑。）

    第一个子目标中 [n] 被换成 [0]。这里没有引入新变量（所以 [as ...]
    的第一部分为空），目标变成 [0 + 0 = 0]，化简即得。

    第二个子目标中 [n] 被换成 [S n']，关于 [n'] 的
    【归纳假设|Induction Hypothesis】[n' + 0 = n'] 以 [IHn'] 之名
    加入语境。这两个名字写在 [as...] 子句的第二部分。此时目标是
    [S n' = (S n') + 0]，可化简为 [S n' = S (n' + 0)]，
    再由 [IHn'] 得出。 *)

Theorem minus_n_n : forall n,
  minus n n = 0.
Proof.
  (* 已在课上完成 *)
  intros n. induction n as [| n' IHn'].
  - (* n = 0 *)
    simpl. reflexivity.
  - (* n = S n' *)
    simpl. rewrite -> IHn'. reflexivity.  Qed.

(** （其实在这些证明中 [intros] 是多余的：对含有量化变量的目标
    使用 [induction] 时，Rocq 会自动把所需变量移入语境。） *)

(** **** 练习： 2 stars，标准，特别有用 (basic_induction)

    用归纳法证明以下命题。你可能需要用到先前证过的结果。 *)

Theorem mul_0_r : forall n:nat,
  n * 0 = 0.
Proof.
  (* 在这里填写 *) Admitted.

Theorem plus_n_Sm : forall n m : nat,
  S (n + m) = n + (S m).
Proof.
  (* 在这里填写 *) Admitted.

Theorem add_comm : forall n m : nat,
  n + m = m + n.
Proof.
  (* 在这里填写 *) Admitted.

Theorem add_assoc : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (double_plus)

    考虑下面的函数，它把参数翻倍： *)

Fixpoint double (n:nat) :=
  match n with
  | O => O
  | S n' => S (S (double n'))
  end.

(** 用归纳法证明以下关于 [double] 的简单事实： *)

Lemma double_plus : forall n, double n = n + n .
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (eqb_refl)

    下面的定理把 [nat] 上的【计算等价|Computational Equality】[=?]
    与 [bool] 上的【定义等价|Definitional Equality】[=] 联系起来。 *)

Theorem eqb_refl : forall n : nat,
  (n =? n) = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (even_S)

    我们的 [even n] 定义对 [n - 2] 作递归调用，这一点不太方便。
    因此在 [n] 上归纳来证明 [even n] 的性质会更棘手：
    我们可能需要关于 [n - 2] 的归纳假设。
    下面的引理给出 [even (S n)] 的另一种刻画，它与归纳配合得更好： *)

Theorem even_S : forall n : nat,
  even (S n) = negb (even n).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 证明里的证明 *)

(** 和非形式化数学一样，Rocq 中的大证明也常拆成一串定理，
    后面的定理引用前面的。但有时证明会牵涉一些琐碎事实，
    它们太琐碎，普遍意义也不大，不值得单独取一个顶级名字。
    若能就地使用所需事实，再把它作为单独的步骤来证明，就会很方便。
    [replace] 策略正可做到这一点。 *)

Theorem mult_0_plus' : forall n m : nat,
  (n + 0 + 0) * m = n * m.
Proof.
  intros n m.
  replace (n + 0 + 0) with n.
  - reflexivity.
  - rewrite add_comm. simpl. rewrite add_comm. reflexivity.
Qed.

(** 策略 [replace e1 with e2] 会引入两个子目标。
    第一个子目标与调用 [replace] 时的目标相同，只是其中的 [e1]
    已被换成 [e2]。第二个子目标则是等式 [e1 = e2] 本身。 *)

(** 再举个例子，假设要证 [(n + m) + (p + q) = (m + n) + (p + q)]。
    等式 [=] 两侧唯一的差别，是第一个内层 [+] 的两个参数 [m] 与 [n]
    交换了位置，所以似乎可以用加法交换律（[add_comm]）把一边改写成
    另一边。然而 [rewrite] 并不太聪明，不知道该在「何处」施加改写。
    这里一共有三处 [+]，而 [rewrite -> add_comm] 只会影响「最外层」那一处…… *)

Theorem plus_rearrange_firsttry : forall n m p q : nat,
  (n + m) + (p + q) = (m + n) + (p + q).
Proof.
  intros n m p q.
  (* 我们只需把 (n + m) 换成 (m + n)……看起来 add_comm 能搞定！ *)
  rewrite add_comm.
  (* 搞不定……Rocq 改写错了那个加号！ *)
Abort.

(** 要在需要的地方用上 [add_comm]，可以先用 [replace] 把 [n + m]
    改写为 [m + n]，再用 [add_comm] 证明 [n + m = m + n]。 *)

Theorem plus_rearrange : forall n m p q : nat,
  (n + m) + (p + q) = (m + n) + (p + q).
Proof.
  intros n m p q.
  replace (n + m) with (m + n).
  - reflexivity.
  - rewrite add_comm. reflexivity.
Qed.

(* ################################################################# *)
(** * 形式化证明 vs. 非形式化证明 *)

(** 「非形式化证明是算法，形式化证明是代码。」 *)

(** 什么才算一个数学命题 [P] 的成功证明？

    这个问题困扰哲学家已有数千年。一个粗略但实用的回答可以是：
    [P] 的证明是一段书面（或口头）的文本，它让读者或听者确信 [P] 为真，
    也就是为 [P] 的真实性提供了无可辩驳的论证。换言之，证明是一种交流。

    交流的对象有多种。一方面，「读者」可以是像 Rocq 这样的程序，
    此时所灌输的「确信」是：[P] 能从一组确定的形式化逻辑规则中
    机械地推导出来，而证明就是指导程序检验这一点的方案。
    这就是【形式化】证明。

    另一方面，读者也可以是人。此时证明多半用英语或其它自然语言写成，
    因而必然是【非形式化】的，成功的标准也不那么明确。
    一个「有效」的证明要让读者相信 [P]。但同一份证明可能有许多不同的读者：
    有人被某种论证方式说服，有人则不会。有的读者爱钻牛角尖，有的缺乏经验，
    有的只是过于愚钝；要说服他们，只能把论证写得极其细致。
    另一些读者更熟悉这一领域，可能觉得这些细节过于繁杂，以致抓不住整体脉络；
    他们只想了解主要思路，因为自行补上细节，比费力读完一份详尽的书面表述更容易。
    归根结底，没有通用标准，因为没有哪一种非形式化证明的写法能说服
    所有可能的读者。

    不过在实践中，数学家已经发展出一整套丰富的约定和习语来书写复杂的
    数学对象；至少在一个特定的共同体内部，这些约定让交流变得相当可靠。
    这种程式化交流方式的约定，也为评判证明的好坏提供了大致清晰的标准。

    本课程使用 Rocq，所以我们会大量接触形式化证明。但这并不意味着
    可以完全抛开非形式化证明！形式化证明在许多方面很有用，
    但对人与人之间交流思想而言，【并不】十分高效。 *)

(** 例如，下面是一段加法结合律的证明： *)

Theorem add_assoc' : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof. intros n m p. induction n as [| n' IHn']. reflexivity.
  simpl. rewrite IHn'. reflexivity.  Qed.

(** Rocq 对此十分满意。然而人类却很难理解它。
    我们可以用注释和标号让它的结构显得更清晰一些…… *)

Theorem add_assoc'' : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
  intros n m p. induction n as [| n' IHn'].
  - (* n = 0 *)
    reflexivity.
  - (* n = S n' *)
    simpl. rewrite IHn'. reflexivity.   Qed.

(** 如果你熟悉 Rocq，或许能在脑中逐条过一遍策略，
    想象出每处语境和目标栈的状态。可只要证明稍微复杂一点，这就几乎不可能了。

    一个（迂腐的）数学家可能会这样写证明： *)

(** - 【定理】：对于任意 [n]、[m] 和 [p]，

      n + (m + p) = (n + m) + p.

    【证明】：对 [n] 使用归纳法。

    - 首先，设 [n = 0]。我们必须证明

        0 + (m + p) = (0 + m) + p.

      此结论可从 [+] 的定义直接得到。

    - 其次，设 [n = S n']，其中

        n' + (m + p) = (n' + m) + p.

      我们必须证明

        (S n') + (m + p) = ((S n') + m) + p.

      根据 [+] 的定义，该式可写成

        S (n' + (m + p)) = S ((n' + m) + p),

      它由归纳假设直接得出。【证毕】。 *)

(** 证明的总体形式大体相似，这并非偶然：Rocq 的设计使 [induction] 策略
    生成与数学家通常写下的标号相同、顺序也相同的子目标。但细节上有明显差别：
    形式化证明在某些方面更明确（例如使用 [reflexivity]），另一些方面则远远不如。
    特别是，Rocq 证明中任一时刻的「证明状态」都是完全隐含的；
    而非形式化证明会多次提醒读者：证明进行到了哪里。 *)

(** **** 练习： 2 stars，高级，可选 (add_comm_informal)

    把你对 [add_comm] 的解答改写成非形式化证明：

    定理：加法满足交换律。

    证明：(* 在这里填写 *)
*)

(* 不要修改下面这行： *)
Definition manual_grade_for_add_comm_informal : option (nat*string) := None.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (eqb_refl_informal)

    以 [add_assoc] 的非形式化证明为范本，写出下面定理的非形式化证明。
    不要把 Rocq 策略简单转述成中文！

    定理：对任意 [n]，都有 [(n =? n) = true]。

    证明： (* 在这里填写 *)
*)

(* 不要修改下面这行： *)
Definition manual_grade_for_eqb_refl_informal : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 更多练习 *)

(** **** 练习： 3 stars，标准，特别有用 (mul_comm)

    用 [replace] 来帮助证明 [add_shuffle3]。你还不需要用到归纳法。 *)

Theorem add_shuffle3 : forall n m p : nat,
  n + (m + p) = m + (n + p).
Proof.
  (* 在这里填写 *) Admitted.

(** 现在来证明乘法的交换律。（你很可能需要为这个证明寻找（或定义并证明）
    一个「辅助」定理。提示：[n * (1 + k)] 是什么？） *)

Theorem mul_comm : forall m n : nat,
  m * n = n * m.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (more_exercises)

    拿一张纸。对下面每个定理，先【思考】：(a) 它能否只用化简和改写来证明，
    (b) 它是否还需要分类讨论（[destruct]），(c) 它是否还需要归纳。
    先写下你的预判，然后填写证明。（这张纸不必交上来；这只是为了鼓励你
    先想清楚再动手！） *)

Theorem leb_refl : forall n:nat,
  (n <=? n) = true.
Proof.
  (* 在这里填写 *) Admitted.

Theorem zero_neqb_S : forall n:nat,
  0 =? (S n) = false.
Proof.
  (* 在这里填写 *) Admitted.

Theorem andb_false_r : forall b : bool,
  andb b false = false.
Proof.
  (* 在这里填写 *) Admitted.

Theorem S_neqb_0 : forall n:nat,
  (S n) =? 0 = false.
Proof.
  (* 在这里填写 *) Admitted.

Theorem mult_1_l : forall n:nat, 1 * n = n.
Proof.
  (* 在这里填写 *) Admitted.

Theorem all3_spec : forall b c : bool,
  orb
    (andb b c)
    (orb (negb b)
         (negb c))
  = true.
Proof.
  (* 在这里填写 *) Admitted.

Theorem mult_plus_distr_r : forall n m p : nat,
  (n + m) * p = (n * p) + (m * p).
Proof.
  (* 在这里填写 *) Admitted.

Theorem mult_assoc : forall n m p : nat,
  n * (m * p) = (n * m) * p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 从 Nat 到 Bin 再到 Nat *)

(** 回顾我们在 [Basics] 中定义的 [bin] 类型： *)

Inductive bin : Type :=
  | Z
  | B0 (n : bin)
  | B1 (n : bin)
.
(** 在开始下一个练习之前，请把下面 [incr] 和 [bin_to_nat] 的占位定义
    替换成你在 [Basics] 中给出的解答，这样本文件就能独立评分。 *)

Fixpoint incr (m:bin) : bin
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Fixpoint bin_to_nat (m:bin) : nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 在 [Basics] 中，我们对 [bin_to_nat] 做过一些单元测试，
    但没有证明其正确性。现在来证。 *)

(** **** 练习： 3 stars，标准，特别有用 (binary_commute)

    证明下图可交换：

                            incr
              bin ----------------------> bin
               |                           |
    bin_to_nat |                           |  bin_to_nat
               |                           |
               v                           v
              nat ----------------------> nat
                             S

    也就是说，二进制数先自增再转成（一进制）自然数，
    与先转成自然数再自增，结果相同。

    如果你想修改之前对 [incr] 或 [bin_to_nat] 的定义，让此性质更容易证明，
    请随意！ *)

Theorem bin_to_nat_pres_incr : forall b : bin,
  bin_to_nat (incr b) = 1 + bin_to_nat b.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (nat_bin_nat) *)

(** 编写一个函数，将自然数转换为二进制数。 *)

Fixpoint nat_to_bin (n:nat) : bin
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 证明：从任意 [nat] 出发，转成 [bin] 再转回来，会得到同一个 [nat]。

    提示：把之前关于 [incr] 的练习当作【引理|Lemma】，这个证明应当能
    顺利完成。若不能，请重新审视相关函数的定义，看它们是否比必要的更复杂。
    归纳证明的形状会与被验证程序的【递归结构|Recursive Structure】相匹配，
    所以请让递归尽量简单。 *)

Theorem nat_bin_nat : forall n, bin_to_nat (nat_to_bin n) = n.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 从二进制到自然数再回到二进制（进阶） *)

(** 反方向行不通：从 [bin] 转到 [nat] 再转回 [bin] 会出问题。
    也就是说，下面的定理并不成立。 *)

Theorem bin_nat_bin_fails : forall b, nat_to_bin (bin_to_nat b) = b.
Abort.

(** 我们来探究该定理为何失败，以及如何证明它的一个修改版。
    先从一些看似无关、但最终会用到的引理开始。 *)

(** **** 练习： 2 stars，高级 (double_bin) *)

(** 证明这个关于 [double] 的引理，它是我们在本章前面定义的。 *)

Lemma double_incr : forall n : nat, double (S n) = S (S (double n)).
Proof.
  (* 在这里填写 *) Admitted.

(** 现在为 [bin] 定义一个类似的倍增函数。 *)

Definition double_bin (b:bin) : bin
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 检查你的函数是否正确地将零倍增。 *)

Example double_bin_zero : double_bin Z = Z.
(* 在这里填写 *) Admitted.

(** 证明这个与 [double_incr] 对应的引理。 *)

Lemma double_incr_bin : forall b,
    double_bin (incr b) = incr (incr (double_bin b)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 让我们回到想要的定理： *)

Theorem bin_nat_bin_fails : forall b, nat_to_bin (bin_to_nat b) = b.
Abort.

(** 该定理之所以不成立，是因为对某些 [bin]，我们不一定回到
    【原始】的 [bin]，而可能得到一个【等价|Equivalent】的 [bin]。
    （这个概念我们有意不定义，留给你思考。）

    请在下面的注释中解释失败原因。你的解释不会被评分，
    但在进入下一部分之前，最好先在脑中把它弄清楚。若卡住了，
    想想 [double_bin] 的其它实现：它们可能不满足 [double_bin_zero]，
    其它方面却看似正确。 *)

(* 在这里填写 *)

(** 为了解决这个问题，可以引入一个【规范化|Normalization】函数，
    从所有彼此等价的 [bin] 中选出最简单的那个。然后证明：从 [bin] 转到
    [nat] 再转回来，会得到那个经过规范化的、最简单的 [bin]。 *)

(** **** 练习： 4 stars，高级 (bin_nat_bin) *)

(** 定义 [normalize]。你需要让它的定义尽量简单，以便后面的证明顺利进行。
    不要用 [bin_to_nat] 或 [nat_to_bin]，但要用 [double_bin]。

    提示：把递归组织成【总是】走到 [bin] 的末尾，并且每一位【只】处理一次。
    不要试图「预读」后面的位。 *)

Fixpoint normalize (b:bin) : bin
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 继续之前，最好做几个 [Example] 证明，检查 [normalize] 的定义是否符合预期。
    它们不会被评分，但请在下面填上。 *)

(* 在这里填写 *)

(** 最后，证明主定理。归纳情况可能有点棘手。

    提示：先试着证明主命题，看在哪里卡住；再看能否找到一个引理
    （它或许需要自己的归纳证明），让主证明取得进展。我们有一个用于 [B0]
    情况的引理（它也会用到 [double_incr_bin]），以及另一个用于 [B1]
    情况的引理。 *)

Theorem bin_nat_bin : forall b, nat_to_bin (bin_to_nat b) = normalize b.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* 2026-12-03 20:26 *)
