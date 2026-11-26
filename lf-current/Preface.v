(** * Preface: 前言 *)

(* ################################################################# *)
(** * 欢迎 *)

(** 这里是【《软件基础》】系列书籍的起点。本书阐明了可靠软件背后的
    数学根基。主题包括基本的逻辑概念、计算机辅助定理证明、Rocq
    证明助理、函数式编程、操作语义，以及论证程序的逻辑与技术。
    此外还有静态类型系统、基于性质的随机测试、实践中 C 代码的
    验证，以及安全性。
    本书面向广大读者，从高年级本科生到研究生、科研工作者。
    阅读本书无需逻辑学或程序语言背景，但一定的数学基础会有所帮助。

    本书最大的创新之处在于：全文均已形式化并由机器检验。换言之，
    本书内容就是 Rocq 脚本，可在 Rocq 的交互界面下阅读。书中大部分
    习题也在 Rocq 中完成。

    本书中的文件都经过了精心组织：核心章节作为主线贯穿始终，涵盖
    了一学期的内容；「支线」中则包含附加的主题。所有核心章节都
    适合高年级本科生和研究生学习。

    本书为第一卷【《逻辑基础》】。它介绍了函数式编程的基本概念、
    构造逻辑以及 Rocq 证明助理，为其余诸卷的学习奠定了基础。 *)

(* ################################################################# *)
(** * 概览 *)

(** 构建可靠的软件非常困难。现代系统规模庞大、结构复杂、参与人员
    众多，承载的需求也五花八门。在这样的系统上做出「差不多正确」的
    软件已极为困难，更别说百分之百正确了。与此同时，信息处理技术
    继续渗透到社会的各个角落，程序错误和漏洞的代价越来越高昂。

    为了应对这些挑战，计算机科学家和软件工程师发展了多种提升软件
    质量的方法。有给软件项目团队的管理建议（如
    【极限编程|Extreme Programming】）；有库的设计原理（如
    【模型-视图-控制器|Model-View-Controller】、
    【发布-订阅模式|Publish-Subscribe】）；有编程语言的设计哲学
    （【面向对象编程|Object Oriented Programming】、
    【面向剖面编程|Aspect Oriented Programming】、
    【函数式编程|Functional Programming】）；还有用于阐明和论证
    软件性质的数学技术，以及验证这些性质的工具。
    【《软件基础》】系列着重于最后一种方法。

    本书将以下三种概念穿插在一起：

    （1）【逻辑学|Logic】中的基本工具，用于准确地提出并论证关于程序的假设；

    （2）【证明助理|Proof Assistant】用于构造严谨的逻辑论据；

    （3）【函数式编程|Functional Programming】思想。它既是一种
         简化程序论证的编程方法，又架起程序和逻辑学之间的桥梁。 *)

(* ================================================================= *)
(** ** 逻辑学 *)

(** 逻辑学是研究*证明*的领域：对特定命题的真伪给出确凿的论证。
    论述逻辑学在计算机科学中核心作用的书籍汗牛充栋。
    Manna 和 Waldinger 称它为「计算机科学的微积分」。Halpern 等人
    的论文 _On the Unusual Effectiveness of Logic in Computer Science_
    则罗列了大量例子，说明逻辑学为计算机科学带来关键工具与深刻
    洞察。他们发现：「实际上，逻辑学对计算机科学来说远比在数学中
    更加有效。这相当引人注目，特别是过去一百年来，逻辑学发展的
    动力大都来自数学。」

    具体来说，【归纳证明|Inductive Proof】的基本概念在计算机科学中
    无处不在。你以前肯定见过它们，比如在离散数学或算法分析中。不过
    在本课程中，我们会在你未曾涉及的深度下探讨它们。 *)

(* ================================================================= *)
(** ** 证明助理 *)

(** 逻辑学和计算机科学之间的思想交流并不是单向的。计算机科学也
    为逻辑学做出了重要贡献。其中之一是发展了帮助构造逻辑命题
    证明的软件工具。这些工具分为两大类：

       - 【自动定理证明器|Automatic Theorem Prover】
         提供了一键式操作：给它一个命题，它返回【'真'】或【'假'】
         （有时是【'未知：超时'】）。尽管它们的推理能力仅限于特定
         种类，近些年却快速成熟，已应用到多种场景。此类工具包括
         SAT 求解器、SMT 求解器以及【模型检查器|Model Checker】。

       - 【证明助理|Proof Assistant】是一种混合式工具。它把证明
         构建中比较常规的部分自动化，更困难的部分则交给人类。
         广泛使用的证明助理包括 Isabelle、Agda、Twelf、ACL2、
         PVS 以及 Rocq 等等。

    本课程围绕 Rocq 展开。它自 1983 年以来主要在法国开发，近年来
    吸引了大量来自研究机构和业界的用户。Rocq 为机器验证的形式化
    论证提供了丰富的交互式开发环境。Rocq 系统的内核是一个简单的
    证明检查器，它保证只会执行正确的推理步骤。在此内核之上，
    Rocq 提供了高级的证明开发功能，包括一个庞大的库，其中包含
    各种定义和引理；强大策略，用于半自动化地构造证明；还有一个
    专用的编程语言，能为特殊情况定义新的自动证明策略。

    Rocq 已成为跨计算机科学和数学研究的关键推动者：

    - 作为一个【'编程语言的建模平台'】，Rocq 是研究人员描述和论证
      复杂语言定义的标准工具。例如，它被用来检查 JavaCard 平台的
      安全性，得到了最高等级的通用准则验证；它还被用在 x86 和
      LLVM 指令集以及 C 等编程语言的形式化规范中。

    - 作为一个【'形式化软件验证的开发环境'】，Rocq 被用来构建：
      CompCert，一个完全验证的 C 优化编译器；
      CertiKos，一个完全验证的工具，用于证明涉及浮点数的精妙
      算法的正确性；Rocq 也是 CertiCrypt 的基础，一个用于论证
      密码学算法安全性的环境。Rocq 还被用来构建开源 RISC-V
      处理器架构的验证实现。

    - 作为一个【'依值类型函数式编程的现实环境'】，Rocq 激发了大量
      创新。例如 Ynot 系统嵌入了「关系式霍尔推理」（一个
      【'霍尔逻辑'】 的扩展，我们之后会看到它）。

    - 作为一个【'高阶逻辑的证明助理'】，Rocq 被用来验证数学中一些
      重要的结果。例如，Rocq 能在证明中包含复杂计算，这使其开发
      出了第一个形式化验证的四色定理证明。此前数学家们对该证明
      颇有争议，因为它需要用程序检验大量组态。在 Rocq 的形式化中，
      所有东西都被检验过，自然也包括计算的正确性。近年来，
      Feit-Thompson 定理经过更大的努力用 Rocq 形式化了。它是对
      有限单群进行分类的十分重要的第一步。  *)

(* ================================================================= *)
(** ** 函数式编程 *)

(** 【函数式编程|Functional Programming】一词有两层含义。它既指
    一组可以在几乎任何编程语言中使用的【习语|Idiom】，也指一族
    以这些习语为侧重点设计的编程语言，包括
    Haskell、OCaml、Standard ML、F##、Scala、Scheme、Racket、
    Common Lisp、Erlang 还有 Rocq。

    函数式编程已经有数十年的历史了。实际上，它的根源可以追溯到
    1930 年代 Church 发明的 λ-演算，那时还没有电子计算机呢！
    自 90 年代初以来，函数式编程激起了业内软件工程师和语言设计者
    的浓厚兴趣。它还在 Jane Street Capital、Microsoft、Facebook、
    Twitter 和 Ericsson 等公司的高价值系统中发挥着关键作用。

    函数式编程最根本的原则是，计算应当尽可能地【纯粹|Pure】。
    也就是说，执行代码的唯一作用应当是产生一个结果。计算不应有
    【副作用|Side Effect】：它与输入/输出、可变量的赋值、指针
    重定向等相分离。例如，【指令式|Imperative】的排序函数会接受
    一个数字列表，通过重组指针使列表得以排序；而一个纯粹的排序
    函数则接受一个列表，返回一个含有同样数字、但已排好序的新列表。

    这种编程风格最明显的好处之一，是它让程序更容易理解和论证。
    如果对某个数据结构的所有操作都返回新结构，旧结构保持不变，
    那么就无需担心它的共享方式。程序一部分的改变不会破坏
    另一部分依赖的性质。在并发程序中，线程间共享的每一个可变
    状态都是致命 Bug 的潜在来源，因此这方面的考虑尤为关键。
    事实上，业界最近对函数式编程的兴趣大部分来源于此，即它在
    并发中表现出的简单行为。

    人们对函数式编程感到兴奋的另一个原因与前文相关。函数式程序
    通常比指令式程序更容易并行化，也更容易物理分布。如果一个
    计算除了产生结果之外没有别的作用，那么它在【何时|When】执行
    便不再重要。同样，如果一个数据结构不会被破坏性地修改，那么
    它可以跨核心或跨网络随意复制。其实，「【映射-归约|Map-Reduce】」
    的习语就是函数式编程的经典示例。它在大规模分布式查询处理器
    （如 Hadoop）中处于核心地位，并被 Google 用来索引整个互联网。

    对本课程而言，函数式编程还有另一个重要的吸引力：它在逻辑和
    计算机科学之间架起了一座桥梁。事实上，Rocq 本身就是两者的
    结合。它既是一个小巧却极富表达力的函数式编程语言，又是一组
    用于陈述和证明逻辑断言的工具。再深入一步就会发现，Rocq 的
    这两方面其实基于完全相同的底层机制：
    【证明即程序|Proofs are Programs】，可谓殊途同归。 *)

(* ================================================================= *)
(** ** Rocq vs. Coq *)

(** 在 2025 年之前，Rocq 证明器被称为 Coq。根据官方网页的说法：
「『Coq』这个名字源于构造演算（CoC），它是 Rocq 证明器的基础
系统，以及它的创建者之一 Thierry Coquand。此外，它还致敬了
法国的国鸟，公鸡。新的名称『Rocq』是为了纪念 Inria Rocquencourt，
该证明器的最初开发地。它也暗指神话中的巨鸟 Roc（或 Rokh），
象征着力量，并且与公鸡有着某种联系。此外，这个名字传达了
一种稳固感，它与音乐的意外联系也增添了一种悦耳的韵味。」

当前版本的《软件基础》仍处于过渡阶段，你会同时看到对 Coq 和
Rocq 的引用。*)

(* ================================================================= *)
(** ** 扩展阅读 *)

(** 本书旨在自成一体。想要深入研究特定主题的读者，可以在
    [Postscript] 一章中找到推荐的扩展阅读。所有引用的
    参考文献可在 [Bib] 文件中找到。 *)

(* ################################################################# *)
(** * 实践指南 *)

(* ================================================================= *)
(** ** 系统要求 *)

(** Rocq 可以在 Windows、Linux 和 macOS 上运行。本书中的文件均已通过了
    Rocq 9.0.0 的测试。 *)

(* ----------------------------------------------------------------- *)
(** *** 推荐的安装方法：VSCode + Docker *)

(** 我们推荐用 Visual Studio Code 编辑器结合 Docker 虚拟化平台来
    编译 Rocq 脚本。这样无需单独安装任何 Rocq 版本。大多数
    《软件基础》读者都适合此方法。

    - 从 {https://www.docker.com/get-started/} 安装 Docker，或确认
      你的既有安装已更新至最新版本。

    - 确保 Docker 正在运行。

    - 从 {https://code.visualstudio.com} 安装 VSCode 并启动它。
    - 从 {https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers}
      安装 VSCode 的 Dev Containers 扩展。

      （请注意，这个扩展只能在官方版本的 VSCode 上使用，而不能在一些 VSCode 分叉版本如 VsCodium 上使用。）

    - 从 {https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers}
      安装 VSCode 的 Dev Containers 扩展。

      （请注意，此扩展只适用于官方版本的 VSCode，无法在一些 VSCode 分支版本如 VsCodium 上使用。）

    - 下载提供的 [.tgz] 文件，将本卷的 SF 解压到一个目录。
      除了每个章节的 [.v] 文件外，此目录还将包含一个 [.devcontainer] 子目录，
      其中包含关于 VSCode 如何找到适当 Docker 镜像和 [_CoqProject] 文件的说明，
      后者的存在会触发 VSRocq 扩展。

    - 在 VSCode 中，使用 [文件 > 打开文件夹] 打开新目录。
      VSCode 应该询问你是否要在关联的 Docker 容器中运行项目。
      （如果它没有询问你，你可以按下 F1 打开命令面板并运行命令 「Dev
      Containers: Reopen in Container」。）

      这一步可能需要一些时间。

    - 检查 VSRocq 是否正常工作。双击左侧列表中的文件 [Basics.v]
      （你应该在打开的窗口中看到一个闪烁的光标；如果没有，点击
      该窗口即可选中它），然后按几次 [alt+downarrow]
      （在 MacOS 上是 [control+option+downarrow]）。你应该看到光标
      在文件中移动，并且光标上方的区域会被高亮显示。

      - 如果 VSRocq 不起作用，你会收到一个错误提示，指出 [vsrocqtop] 未找到。
        这时，你可以打开容器中的新终端（你可以通过打开命令面板并运行命令
        「Terminal: Create New Terminal」 来实现），并运行命令 [which vsrocqtop]。
        这应该会打印出容器中 VSRocq 的安装路径。将这个路径复制并粘贴到
        VSRocq 扩展设置中的 「VSRocq: Path」 文本框中（可通过在 VSRocq 扩展页面
        上点击齿轮图标来访问），然后重新加载窗口。

    - 要查看其他可用的按键绑定，请按下 F1 并输入 [Coq:]，或访问 VSRocq 的网页：
      {https://github.com/rocq-prover/vsrocq}。 *)

(* ================================================================= *)
(** ** 另一种安装方法 *)

(** 如果你愿意，还有其他几种使用 Rocq 的方法。你需要：

    - 安装当前版本的 Rocq，可从 Rocq 的主页（{https://rocq-prover.org/install}）获取，
      「Rocq Platform」提供了对大多数人来说最方便的体验，
      尤其是在 Windows 上。

    - 一个用于与 Rocq 交互的集成开发环境（IDE），目前有几种选择：

        - _VsRocq_ 是一个 Visual Studio Code 扩展，它提供了一个简单的界面，
          就像熟悉的 IDE 一样。 这个选项是推荐的默认选项。

          VsRocq 可以用作普通的 IDE，也可以与 Docker 结合使用（请参见下面），
          以获得轻量级安装体验。

        - _Proof General_ 是一个基于 Emacs 的 IDE。熟悉 Emacs 的用户通常
          更偏好它。它需要单独安装（谷歌搜索「Proof General」，
          但一般来说，你只需要执行以下操作：[M-x package-list-packages]，
          然后从列表中选择 [proof-general] 包，按 [i] 键进行安装，然后按 [x] 键执行。）

          你只需要知道少数 ProofGeneral 命令就可以方便地使用它。 它们是：

          - [C-c C-n]：将下一个命令发送到 Rocq。
          - [C-c C-u]：撤销（撤回）最近执行的命令。
          - [C-c C-RET]：将当前光标位置之前的所有内容提交给 Rocq 进行处理。
          - [C-c C-.]：将光标移动到最后一个已处理的命令的末尾。
          - [C-c .]：切换「自动终止符模式」。 当此模式打开时，
            只需输入一个点号即可将当前命令发送到 Rocq（通常您必须输入一个点，
            然后输入 [C-c C-n]）。

          喜欢在 Emacs 中使用 Rocq 的用户可能想了解诸如 [company-coq]
          和 [control-lock] 之类的扩展。

        - _RocqIDE_ 是一个简单的独立 IDE。它与 Rocq 平台一起分发，
          因此安装后应该立即可用。它也可以从头开始编译，但在某些平台上，
          这可能涉及安装额外的 GUI 库等软件包。

          喜欢 RocqIDE 的用户可以考虑关掉以下两个模式：
          「asynchronous」和「error resilience」：

          coqide -async-proofs off \
                 -async-proofs-command-error-resilience off Foo.v &
*)

(* ================================================================= *)
(** ** 练习 *)

(** 每一章都包含大量的习题。每个习题都标有「星级」，含义如下：

       - 一星：很简单的习题，强调课程的重点。对于大部分读者而言，
         一两分钟应该足够了。养成看到一个做一个的习惯。

       - 二星：直截了当的习题（5 到 10 分钟）。

       - 三星：需要一点思考的习题（10 分钟到半小时）。

       - 四或五星：更加困难的习题（半小时以上）。

    在课堂上使用 SF 的教师应注意，自动评分器会给较难的练习题额外加分：

      1 star  = 1 point
      2 stars = 2 points
      3 stars = 3 points
      4 stars = 6 points
      5 stars = 10 points

    有些习题标注为「进阶」，有些习题标注为「可选」。
    只做非进阶、非可选的习题已经能将核心概念掌握得很不错了。
    可选习题为一些关键概念提供额外练习，还涉及一些读者可能感兴趣的
    次级主题。进阶练习则留给想要更多挑战和更深理解的读者。

     【请勿公布习题解答！】

    《软件基础》已被广泛用于自学和大学课程。如果习题解答很容易获得，
    本书的效用将大打折扣，对会为作业评分的大学课程尤其如此。
    我们特别请求读者，切勿将习题答案放在任何能够被搜索引擎找到的地方。 *)

(* ================================================================= *)
(** ** 下载 Rocq 文件 *)

(** 本书的「英文发布版」以及所有源代码的压缩包
    （其中包含一组 Rocq 脚本和 HTML 文件）可访问
    {https://softwarefoundations.cis.upenn.edu} 获取。

    本书的中文版和压缩包可访问 {https://github.com/Rocq-zh/SF-zh} 获取。

    如果你在课程中使用本书，教授可能会让你用本地修改版。
    此时应当用它们而非发布版，以便获得该学期的所有本地更新。 *)

(* ================================================================= *)
(** ** 章节依赖 *)

(** 章节之间的依赖关系图以及建议的学习路线可以在文件
    [deps.html]
    中查看。 *)

(* ================================================================= *)
(** ** 推荐的引用格式 *)

(**  如果你想在自己的作品中引用本书，请采用以下格式：

    @book            {Pierce:SF1,
    author       =   {Benjamin C. Pierce and
		      Arthur Azevedo de Amorim and
		      Chris Casinghino and
		      Marco Gaboardi and
		      Michael Greenberg and
		      Cătălin Hriţcu and
		      Vilhelm Sjöberg and
		      Brent Yorgey},
    editor       =   {Benjamin C. Pierce},
    title        =   "逻辑基础",
    series       =   "Software Foundations",
    volume       =   "1",
    year         =   "2026",
    publisher    =   "Electronic textbook",
    note         =   {Version 7.1, \URL{http://softwarefoundations.cis.upenn.edu}}
    }
*)

(* ################################################################# *)
(** * 资源 *)

(* ================================================================= *)
(** ** 模拟题 *)

(** 宾夕法尼亚大学的 CIS500（软件基础）课程提供了大量的考试大纲，
    见 {https://www.seas.upenn.edu/~cis500/current/exams/index.html}。
    近年来书中的记法有所变动，但大部分问题仍与本文对应。 *)

(* ================================================================= *)
(** ** 课程视频 *)

(** 【《逻辑基础》】夏季加强班（DeepSpec 夏季班系列之一）的课程讲义可访问
    {https://deepspec.org/event/dsss17} 和 {https://deepspec.org/event/dsss18/}
    获取。2017 年的视频清晰度不高，但在之后的课程中会更好。 *)

(* ################################################################# *)
(** * 对授课员的要求 *)

(** 如果你想用这些课件授课，或用《软件基础》自学并发现了一些想
    帮忙改进、补充的内容，我们欢迎你的贡献！诚挚邀请你加入 SF
    私有 git 仓库。

    法律上要保持简单，责任也要单一：万一将来需要调整许可条款或
    再许可，得有一个明确的责任方。为此，我们要求所有贡献者
    （即可访问开发者仓库的人）把其贡献的版权按如下方式授予
    相应的「作者记录」：

      - I hereby assign copyright in my past and future contributions
        to the Software Foundations project to the Author of Record of
        each volume or component, to be licensed under the same terms
        as the rest of Software Foundations.  I understand that, at
        present, the Authors of Record are as follows: For Volumes 1
        and 2, known until 2016 as "Software Foundations" and from
        2016 as (respectively) "Logical Foundations" and "Programming
        Foundations," and for Volume 4, "QuickChick: Property-Based
        Testing in Rocq," the Author of Record is Benjamin C. Pierce.
        For Volume 3, "Verified Functional Algorithms," and volume 5,
        "Verifiable C," the Author of Record is Andrew W. Appel. For
        Volume 6, "Separation Logic Foundations," the author of record
        is Arthur Chargueraud. For Volume 7, "Security Foundations," the
        author of record is Catalin Hritcu. For components outside of
        designated volumes (e.g., typesetting and grading tools and other
        software infrastructure), the Author of Record is Benjamin C.
        Pierce.

    要参与贡献，请向 Benjamin Pierce 发送一封电子邮件，
    介绍一下自己，说明你打算如何使用这些材料，信中需包含
    (1) 上面的版权移交文本，以及 (2) 你的 Github 用户名。

    我们会为你开通 Git 源码库和开发者邮件列表的访问权限。源码库中的
    [INSTRUCTORS] 和 [CONTRIBUTING] 文件有更多说明。 *)

(* ################################################################# *)
(** * 译本 *)

(** 感谢翻译志愿者团队的努力，【《软件基础》】
    已有日文版可以阅读 {http://proofcafe.org/sf}。
    中文版还在填坑，你可以访问 {https://rocq-zh.github.io/SF-zh/} 阅读，
     或加入 {https://github.com/Rocq-zh} 参与翻译并提交 Pull Request。 *)

(* ################################################################# *)
(** * 鸣谢 *)

(** 【《软件基础》】 系列的开发，部分由【国家科学基金会|National Science Foundation】
    在 NSF 科研赞助 1521523 号【深度规范科学|The Science of Deep Specification】下提供支持。 *)

(* 2026-11-26 15:54 *)
