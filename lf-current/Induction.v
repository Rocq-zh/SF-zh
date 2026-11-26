(** * Induction: 归纳证明 *)

(* ################################################################# *)
(** * 单独编译 *)

(** 在开始本章之前，我们需要把上一章中所有的定义都导入进来： *)

From LF Require Export Basics.

(** 为了让这个 [Require] 命令正常工作，Rocq 需要找到上一章
    （[Basics.v]）编译后的版本。这个编译后的版本被称为 [Basics.vo]，
    类似于从 [.java] 源文件编译出来的 [.class] 文件，
    以及从 [.c] 文件编译出来的 [.o] 文件。

    为了编译 [Basics.v] 并获得 [Basics.vo]，请首先确保文件 [Basics.v]、
    [Induction.v] 和 [_CoqProject] 都在当前目录下。

    [_CoqProject] 文件应当只包含以下这行内容：

      -Q . LF

    这会将当前目录（即包含 [Basics.v]、[Induction.v] 等文件的「.」目录）
    映射到前缀（或「【逻辑目录|Logical Directory】」）「LF」。
    Proof General、CoqIDE 和 VSRocq 会自动读取 [_CoqProject]，
    从而得知在何处寻找库 [LF.Basics] 对应的 [Basics.vo] 文件。

    一旦文件准备就绪，有多种方式可以从 IDE 中构建 [Basics.vo]，
    或者你也可以通过命令行来构建它。在 IDE 中……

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

     - 首先，使用 Rocq 自带的 [rocq makefile] 工具生成 [Makefile]。
       （如果你是将整个卷作为一个归档文件获取的，[Makefile] 应该已经存在，
       你可以跳过这一步。）

         rocq makefile -f _CoqProject *.v -o Makefile

       每当你在该目录下添加或删除 Rocq 文件时，都应当重新运行该命令。

     - 现在运行 [make]，并指定对应的 [.vo] 文件为目标，即可编译 [Basics.v]：

         make Basics.vo

       不带参数则编译目录下所有文件：

         make

     - 幕后，[make] 调用的是 Rocq 编译器 [rocq compile]。
       你也可以直接运行 [rocq compile]：

         rocq compile -Q . LF Basics.v

     - [make] 还会计算源文件间的依赖，并按正确顺序编译。
       所以通常优先用 [make]，而非直接运行 [rocq compile]。
       若非得手动编译，也可以按进度逐个文件来（这并不算糟）。
       例如，开始本章前先运行：

        rocq compile -Q . LF Basics.v

       本章完成后，再运行：

        rocq compile -Q . LF Induction.v

       为下一章做好准备。若删掉了 .vo 文件，请按上述顺序再跑一遍。

    故障排除：

     - 对于上述许多方法，你需要确保 [rocq] 可执行文件在你的环境变量 [PATH] 中。

     - 如果你遇到有关缺失标识符的抱怨，可能是因为没有正确设置 Rocq 的
       「【加载路径|Load Path】」。命令 [Print LoadPath.] 可能有助于排查此类问题。

     - 若编译后面的章节时看到类似信息：

        Compiled library Induction makes inconsistent assumptions over
        library Basics

       常见原因是 [Basics] 改过并重新编译了，但依赖它的 [Induction] 没有。
       请重新编译 [Induction]。若受影响文件太多，就全部重编
       （例如 [make]；若仍不行，用 [make clean; make]）。

     - 如果你在本书后面的内容中遇到了缺失标识符的抱怨，可能也是因为没有正确设置
       Rocq 的「加载路径」。命令 [Print LoadPath.] 对解决此类问题可能会有所帮助。

       特别是，如果你看到类似以下的信息：

           Compiled library Foo makes inconsistent assumptions over
           library Bar

       请检查你的机器上是否安装了多个 Rocq。这可能是因为你在终端窗口中执行的命令
       （如 [rocq compile]）获取的是与 Proof General 或 CoqIDE 中执行时不同的 Rocq 版本。

     - 再给 CoqIDE 用户提一句：若看到 [Error: Unable to locate
       library Basics]，多半是「CoqIDE 内部」编译与「命令行用 [rocq]」
       编译不一致。系统上装了两个不兼容的 Rocq 时常见
       （一个给 CoqIDE，一个给终端的 [rocq]）。
       此时应只用 CoqIDE 编译（菜单里选「make」），不要再直接用 [rocq]。 *)

(* ################################################################# *)
(** * 归纳证明 *)

(** 我们只用 [reflexivity] 就证明了 [0] 是 [+] 的左幺元。
    不过我们也注意到要证明它也是【右】幺元的话... *)

Theorem add_0_r_firsttry : forall n:nat,
  n + 0 = n.

(** ...事情就没这么简单了。只应用 [reflexivity] 的话不起作用，因为 [n + 0]
    中的 [n] 是任意未知数，所以在 [+] 的定义中 [match] 匹配无法被化简。  *)

Proof.
  intros n.
  simpl. (* Does nothing! *)
Abort.

(** 即便用 [destruct n] 分类讨论也好不了多少：[n = 0] 的分支很顺利；
    但 [n = S n'] 的分支会以同样的方式卡住。 *)

Theorem add_0_r_secondtry : forall n:nat,
  n + 0 = n.
Proof.
  intros n. destruct n as [| n'] eqn:E.
  - (* n = 0 *)
    reflexivity. (* 虽然目前还没啥问题... *)
  - (* n = S n' *)
    simpl.       (* ...不过我们又卡在这儿了 *)
Abort.

(** 还可以再用 [destruct n'] 推进一步。但 [n] 可以任意大，
    照这条路走下去永远证不完。 *)

(** 要证明关于数字、列表等归纳定义集合的有趣事实，
    通常需要更强的推理原理：【归纳】。

    回想【自然数的归纳法则】。你在高中数学、离散数学等课程里可能学过它。
    若 [P(n)] 是关于自然数 [n] 的命题，要证明 [P] 对所有自然数 [n] 成立，
    可以这样推理：
         - 证明 [P(O)] 成立；
         - 证明对任何 [n']，若 [P(n')] 成立，则 [P(S n')] 也成立。
         - 于是 [P(n)] 对所有 [n] 都成立。

    Rocq 中的步骤相同，只是出现顺序往往相反。
    我们先有「证明 [P(n)] 对所有 [n] 成立」这一目标，
    再用 [induction] 策略把它拆成两个子目标：证明 [P(O)]，
    以及证明 [P(n') -> P(S n')]。
    下面就是对该定理的用法：... *)

Theorem add_0_r : forall n:nat, n + 0 = n.
Proof.
  intros n. induction n as [| n' IHn'].
  - (* n = 0 *)    reflexivity.
  - (* n = S n' *) simpl. rewrite -> IHn'. reflexivity.  Qed.

(** 和 [destruct] 一样，[induction] 也能用 [as...] 子句
    给子目标里的变量命名。这次有两个子目标，所以 [as...] 有两部分，用 [|] 隔开。
    （严格说，可以不写 [as...]，让 Rocq 自己取名。
    但实践中这样不好，名字往往更难懂。）

    第一个子目标中 [n] 被换成 [0]。没有新变量，所以 [as ...]
    的第一部分为空；目标变成 [0 + 0 = 0]，化简即得。

    第二个子目标中 [n] 被换成 [S n']，对 [n'] 的归纳假设（Inductive
    Hypothesis）[n' + 0 = n'] 以 [IHn'] 之名进入语境。
    这两个名字写在 [as...] 的第二部分。此时目标是
    [S n' = (S n') + 0]，可化简为 [S n' = S (n' + 0)]，
    再由 [IHn'] 得出。 *)

Theorem minus_n_n : forall n,
  minus n n = 0.
Proof.
  (* WORKED IN CLASS *)
  intros n. induction n as [| n' IHn'].
  - (* n = 0 *)
    simpl. reflexivity.
  - (* n = S n' *)
    simpl. rewrite -> IHn'. reflexivity.  Qed.

(** （其实在这些证明中 [intros] 并非必需：对含量化变量的目标用 [induction]
    时，Rocq 会自动把所需变量移入语境。） *)

(** **** Exercise: 2 stars, standard, especially useful (basic_induction)

    用归纳法证明以下命题。你可能需要之前的证明结果。 *)

Theorem mul_0_r : forall n:nat,
  n * 0 = 0.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem plus_n_Sm : forall n m : nat,
  S (n + m) = n + (S m).
Proof.
  (* FILL IN HERE *) Admitted.

Theorem add_comm : forall n m : nat,
  n + m = m + n.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem add_assoc : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (double_plus)

    考虑以下函数，它将参数乘以二： *)

Fixpoint double (n:nat) :=
  match n with
  | O => O
  | S n' => S (S (double n'))
  end.

(** 用归纳法证明以下关于 [double] 的简单事实： *)

Lemma double_plus : forall n, double n = n + n .
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (eqb_refl)

    以下定理将 [nat] 上的「【计算等价|Computational Equality】」[=?]
    与 [bool] 上的「【定义等价|Definitional Equality】」[=] 联系起来。 *)

Theorem eqb_refl : forall n : nat,
  (n =? n) = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (even_S)

    我们的 [even n] 定义对 [n - 2] 做递归调用，这有些不便。
    于是对 [n] 归纳来证 [even n] 的性质会更棘手：
    我们可能需要关于 [n - 2] 的「【归纳假设|Induction Hypothesis】」。
    下面的引理给出 [even (S n)] 的另一种刻画，它更配合归纳： *)

Theorem even_S : forall n : nat,
  even (S n) = negb (even n).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 证明里的证明 *)

(** 和非形式化数学一样，Rocq 中的大证明也常拆成一串定理，
    后面的定理引用前面的。但有时证明会依赖一些琐碎事实。
    这些事实不够一般，不值得单独给顶级名字。
    若能在需要处直接引用、再单独证明，就很方便。
    [replace] 策略正是为此。 *)

Theorem mult_0_plus' : forall n m : nat,
  (n + 0 + 0) * m = n * m.
Proof.
  intros n m.
  replace (n + 0 + 0) with n.
  - reflexivity.
  - rewrite add_comm. simpl. rewrite add_comm. reflexivity.
Qed.

(** 策略 [replace e1 with e2] 会引入两个子目标。
    第一个子目标与我们调用 [replace] 时的目标相同，只是其中的 [e1]
    被替换成了 [e2]。第二个子目标则是等式 [e1 = e2] 本身。 *)

(** 举例来说，假设要证 [(n + m) + (p + q) = (m + n) + (p + q)]。
    等式 [=] 两边只差内层第一个 [+] 的参数 [m] 与 [n] 交换了位置，
    所以似乎该用加法交换律（[add_comm]）把一侧改写成另一侧。
    然而，[rewrite] 不够聪明，不懂该改写哪个「位置」。
    这里共有三处 [+]，而 [rewrite -> add_comm] 只影响「最外层」那处…… *)

Theorem plus_rearrange_firsttry : forall n m p q : nat,
  (n + m) + (p + q) = (m + n) + (p + q).
Proof.
  intros n m p q.
  (* 我们只需要将 (m + n) 交换为 (n + m)... 看起来 add_comm 能搞定！*)
  rewrite add_comm.
  (* 搞不定... Rocq 选错了要改写的加法！ *)
Abort.

(** 为了在需要的地方使用 [add_comm]，我们可以使用 [replace]
    将 [n + m] 改写为 [m + n]，然后使用 [add_comm]
    来证明 [n + m = m + n]。 *)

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

(** 「【非形式化证明是算法，形式化证明是代码。】」 *)

(** 什么样的东西才算数学命题 [P] 的成功证明？

    这个问题困扰哲学家已数千年。这里给一个还算凑合的定义：
    [P] 的证明是一段书面（或口头）文本。它对 [P] 的真作无可辩驳的论证，
    逐步说服读者或听者，使其确信 [P] 为真。换言之，证明是一种交流。

    交流的对象类型不一。一方面，「读者」可以是像 Rocq 这样的程序。
    此时灌输的「确信」是：[P] 能从一组确定的形式化逻辑规则中机械地推导出来。
    证明则是指导程序检验这一点的方法。这就是【形式化】证明。

    另一方面，读者也可以是人。证明可用英语或其它自然语言写，因而必然是【非形式化】的，
    成功的标准也不太明确。一个「有效的」证明要让读者相信 [P]。
    同一证明会有很多读者：有人被某种论证方式说服，有人则不会。
    有的读者爱钻牛角尖，有的缺乏经验，有的只是过于愚钝。
    说服他们往往需要极其细致的论证。
    可熟悉这一领域的读者又可能嫌细节太琐碎，抓不住主线。
    他们更想抓住大意，因为自行补上所需细节，比读事无巨细的描述容易。
    总之，没有通用标准：没有一种写法能说服所有可能的读者。

    不过实践中，数学家已发展出一套描述复杂数学对象的约定和习语。
    这让交流（至少在特定共同体里）相当可靠。这套约定已然成风，
    也给出了判断证明好坏的清晰标准。

    本课程用 Rocq，所以我们会大量接触形式化证明。但这不等于可以抛开非形式化证明！
    形式化证明在很多方面很有用，但对人与人交流思想而言，【并不】十分高效。 *)

(** 例如，下面是一段加法结合律的证明： *)

Theorem add_assoc' : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof. intros n m p. induction n as [| n' IHn']. reflexivity.
  simpl. rewrite IHn'. reflexivity.  Qed.

(** Rocq 对此表示十分满意。然而人类却很难理解它。
    我们可以用注释和标号让它的结构看上去更清晰一点... *)

Theorem add_assoc'' : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
  intros n m p. induction n as [| n' IHn'].
  - (* n = 0 *)
    reflexivity.
  - (* n = S n' *)
    simpl. rewrite IHn'. reflexivity.   Qed.

(** 熟悉 Rocq 的话，你或许能在脑中逐步过一遍策略，
    想象出每处语境和目标栈的状态。可证明稍复杂一点，这就几乎不可能了。

    一个（迂腐的）数学家可能这样写证明： *)

(** - 【定理】：对于任何 [n]、[m] 和 [p]，

      n + (m + p) = (n + m) + p.

    【证明】：对 [n] 使用归纳法。

    - 首先，设 [n = 0]。我们必须证明

        0 + (m + p) = (0 + m) + p.

      此结论可从 [+] 的定义直接得到。

    - 然后，设 [n = S n']，其中

        n' + (m + p) = (n' + m) + p.

      我们必须证明

        (S n') + (m + p) = ((S n') + m) + p.

      根据 [+] 的定义，该式可写成

        S (n' + (m + p)) = S ((n' + m) + p),

      它由归纳假设直接得出。【证毕】。 *)

(** 证明的总体形式大体类似。这并非偶然：Rocq 的设计让 [induction]
    像数学家写的标号一样，按相同顺序生成相同子目标。但细节上有明显差别：
    形式化证明有些地方更明确（例如用 [reflexivity]），有些地方又不够明确。
    特别是，Rocq 证明各处的「证明状态」都完全隐含；
    而非形式化证明常反复提醒读者：证明进行到哪了。 *)

(** **** Exercise: 2 stars, advanced, optional (add_comm_informal)

    将你对 [add_comm] 的解答翻译成非形式化证明：

    定理：加法满足交换律。

    证明：(* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_add_comm_informal : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (eqb_refl_informal)

    以 [add_assoc] 的非形式化证明为范本，写出以下定理的非形式化证明。
    不要只是用中文来解释 Rocq 策略！

    定理：对于任何 [n]，均有 [(n =? n) = true]。

    证明： (* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_eqb_refl_informal : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 更多练习 *)

(** **** Exercise: 3 stars, standard, especially useful (mul_comm)

    用 [replace] 来帮助证明  [add_shuffle3]。你应该不需要使用归纳法。 *)

Theorem add_shuffle3 : forall n m p : nat,
  n + (m + p) = m + (n + p).
Proof.
  (* FILL IN HERE *) Admitted.

(** 现在证明乘法交换律。（你在证明过程中可能想要定义并证明一个辅助定理。
    提示：[n * (1 + k)] 是什么？） *)

Theorem mul_comm : forall m n : nat,
  m * n = n * m.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (more_exercises)

    找一张纸。对于以下定理，首先请 【思考】 (a) 它能否能只用化简和改写来证明，
    (b) 它还需要分类讨论（[destruct]），以及 (c) 它还需要归纳证明。先写下你的
    预判，然后填写下面的证明（你的纸不用交上来，这只是鼓励你先思考再行动！） *)

Theorem leb_refl : forall n:nat,
  (n <=? n) = true.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem zero_neqb_S : forall n:nat,
  0 =? (S n) = false.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem andb_false_r : forall b : bool,
  andb b false = false.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem S_neqb_0 : forall n:nat,
  (S n) =? 0 = false.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem mult_1_l : forall n:nat, 1 * n = n.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem all3_spec : forall b c : bool,
  orb
    (andb b c)
    (orb (negb b)
         (negb c))
  = true.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem mult_plus_distr_r : forall n m p : nat,
  (n + m) * p = (n * p) + (m * p).
Proof.
  (* FILL IN HERE *) Admitted.

Theorem mult_assoc : forall n m p : nat,
  n * (m * p) = (n * m) * p.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 从 Nat 到 Bin 再到 Nat *)

(** 回顾我们在 [Basics] 中定义的 [bin] 类型： *)

Inductive bin : Type :=
  | Z
  | B0 (n : bin)
  | B1 (n : bin)
.
(** 在开始下一个练习之前，请把下面 [incr] 和 [bin_to_nat]
    的占位定义换成你在 [Basics] 中给出的解答。
    这样本文件就能独立评分。 *)

Fixpoint incr (m:bin) : bin
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Fixpoint bin_to_nat (m:bin) : nat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 在 [Basics] 中，我们对 [bin_to_nat] 做过一些单元测试，
    但没有证明其正确性。现在来证。 *)

(** **** Exercise: 3 stars, standard, especially useful (binary_commute)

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
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, standard (nat_bin_nat) *)

(** 编写一个函数，将自然数转换为二进制数。 *)

Fixpoint nat_to_bin (n:nat) : bin
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 证明：从任意 [nat] 出发，转成 [bin] 再转回来，会得到同一个 [nat]。

    提示：这个证明应当能顺利地用之前关于 [incr] 的练习作
    【引理|Lemma】完成。若不能，请重新审视相关函数的定义，
    看它们是否比必要的更复杂。归纳证明的形状会匹配被验证程序的
    【递归结构|Recursive Structure】，所以请让递归尽量简单。 *)

Theorem nat_bin_nat : forall n, bin_to_nat (nat_to_bin n) = n.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 从二进制到自然数再回到二进制（进阶） *)

(** 反方向不行：从 [bin] 转到 [nat] 再转回 [bin] 会出问题。
    也就是说，下面这条「【定理|Theorem】」并不成立。 *)

Theorem bin_nat_bin_fails : forall b, nat_to_bin (bin_to_nat b) = b.
Abort.

(** 我们来探究该定理为何失败，以及如何证明它的一个修改版。
    先从一些看似无关、但最终会用到的引理开始。 *)

(** **** Exercise: 2 stars, advanced (double_bin) *)

(** 证明这个关于 [double] 的引理，它是我们在本章前面定义的。 *)

Lemma double_incr : forall n : nat, double (S n) = S (S (double n)).
Proof.
  (* FILL IN HERE *) Admitted.

(** 现在为 [bin] 定义一个类似的倍增函数。 *)

Definition double_bin (b:bin) : bin
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 检查你的函数是否正确地将零倍增。 *)

Example double_bin_zero : double_bin Z = Z.
(* FILL IN HERE *) Admitted.

(** 证明这个与 [double_incr] 对应的引理。 *)

Lemma double_incr_bin : forall b,
    double_bin (incr b) = incr (incr (double_bin b)).
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** 让我们回到想要的定理： *)

Theorem bin_nat_bin_fails : forall b, nat_to_bin (bin_to_nat b) = b.
Abort.

(** 该定理会失败：对某些 [bin]，我们不一定得到
    【原始】的 [bin]，而可能得到一个「【等价|Equivalent】」的 [bin]。
    （这个概念我们有意不定义，留给你思考。）

    请在下面的注释中解释失败原因。你的解释不会被评分，
    但继续下一部分前，最好先在脑中弄清楚。若卡住了，
    想想 [double_bin] 的其它实现：它们可能不满足 [double_bin_zero]，
    但其它方面看起来是对的。 *)

(* FILL IN HERE *)

(** 为了解决这个问题，可以引入一个【规范化】函数，
    从所有等价的 [bin] 中选出最简单的那个。然后证明：从 [bin] 转到 [nat]
    再转回来，会得到那个经过规范化的、最简单的 [bin]。 *)

(** **** Exercise: 4 stars, advanced (bin_nat_bin) *)

(** 定义 [normalize]。定义要尽量简单，以便后面的证明顺利。
    不要用 [bin_to_nat] 或 [nat_to_bin]，但要用 [double_bin]。

    提示：组织递归，使其【总是】走到 [bin] 末尾，且【只】处理每一位一次。
    不要试图「向后查看」未来的位。 *)

Fixpoint normalize (b:bin) : bin
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 继续之前，最好做几个 [Example] 证明，检查 [normalize] 的定义是否符合预期。
    它们不会被评分，但请在下面填上。 *)

(* FILL IN HERE *)

(** 最后，证明主定理。归纳情况可能有点棘手。

    提示：先尝试证主陈述，看在哪里卡住；再看能否找到一个引理
    （它或许需要自己的归纳证明），让主证明取得进展。我们有一个用于 [B0]
    情况的引理（它也会用到 [double_incr_bin]），以及另一个用于 [B1]
    情况的引理。 *)

Theorem bin_nat_bin : forall b, nat_to_bin (bin_to_nat b) = normalize b.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(* 2026-11-26 07:18 *)
