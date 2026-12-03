(** * Preface: 前言 *)

(* ################################################################# *)
(** * 欢迎 *)

(** 这里是《软件基础》系列电子教材的入口。该系列从不同侧面探讨可靠软件背后的数学根基，
    主题涵盖基本的逻辑概念、计算机辅助定理证明、Rocq 证明器、
    【函数式编程|Functional Programming】、【操作语义|Operational Semantics】、
    论证程序的逻辑与技术，以及【静态类型系统|Static Type System】、基于性质的随机测试、
    实际 C 代码的验证和安全性。本书面向广泛的读者，从高年级本科生到博士生和研究人员。
    阅读本书无需逻辑学或程序语言方面的专门背景，但具备一定的数学素养会有所帮助。

    本系列最根本的新颖之处在于：内容百分之百形式化，并由机器检验；每一本教材本身就是
    一份不折不扣的 Rocq 脚本。这些书应当配合 Rocq 的交互式会话来读，甚至就在会话之中读。
    书中的每个细节都在 Rocq 中完全形式化，大部分习题也被设计成要用 Rocq 来完成。

    每本书的文件都组织为一系列核心章节，内容约合一个学期，并构成连贯的线性叙述；
    此外还有若干「支线」章节，覆盖附加主题。所有核心章节都适合高年级本科生和研究生。

    本书《逻辑基础》为其余各卷奠定基础，向读者介绍函数式编程、构造逻辑和 Rocq
    证明助理的基本思想。 *)

(* ################################################################# *)
(** * 概览 *)

(** 构建可靠的软件很难，极难。现代系统规模庞大、结构复杂、参与人员众多，
    对它们提出的需求也五花八门，因此在这样的系统上做出「差不多正确」的软件已属不易，
    更别说百分之百正确了。与此同时，信息处理日益渗透到社会的各个角落，
    程序错误与安全漏洞的代价也随之大幅上升。

    为应对这些挑战，计算机科学家和软件工程师发展出多种提升软件可靠性的技术，涵盖甚广：
    既有关于软件项目团队管理的建议（如【极限编程|Extreme Programming】），
    也有库与编程语言的设计哲学（如【模型-视图-控制器|Model-View-Controller】、
    【发布-订阅模式|Publish-Subscribe】、【面向对象编程|Object-Oriented Programming】、
    函数式编程等），还有用于精确描述和论证软件性质的数学技术，以及帮助验证这些性质的
    工具。《软件基础》系列关注的正是最后一类工具。

    本书将三条概念线索交织在一起：

    （1）【逻辑学|Logic】中用于提出并论证关于程序的精确断言的基本工具；

    （2）运用【证明助理|Proof Assistant】（或称【证明器|Prover】）构造严谨的逻辑论证；

    （3）函数式编程：它既是一种能简化程序论证的编程方法，也是连接程序与逻辑的桥梁。 *)

(* ================================================================= *)
(** ** 逻辑学 *)

(** 逻辑学研究的是【证明|Proof】：对特定命题为真给出无可辩驳的论证。论述逻辑学在计算机
    科学中核心作用的著作卷帙浩繁。Manna 和 Waldinger 称它为「计算机科学的微积分」，
    Halpern 等人的论文 _On the Unusual Effectiveness of Logic in Computer Science_
    则列举了几十种方式，说明逻辑学如何为计算机科学提供关键工具与深刻洞见。他们指出：
    「事实上，逻辑学在计算机科学中的成效，已明显超过它在数学中的成效。这相当引人注目，
    尤其是过去一百年里，推动逻辑学发展的动力大都来自数学。」

    具体来说，【归纳证明|Inductive Proof】的基本工具在计算机科学中无处不在。
    你以前肯定见过它们，比如在离散数学或算法分析课上，但本课程会比你此前可能接触到的
    程度更深入地考察它们。 *)

(* ================================================================= *)
(** ** 证明助理 *)

(** 逻辑学与计算机科学之间的思想流动并非单向：计算机科学也为逻辑学做出了重要贡献。
    其中之一，是开发出帮助构造逻辑命题证明的软件工具。这类工具分为两大类：

       - 【自动定理证明器|Automated Theorem Prover】提供「一键式」操作：
         你给它一个命题，它返回「真」或「假」（有时则是「不知道：时间用完了」）。
         这类工具的推理能力虽然仍有限，但近几十年来已大为成熟，如今被用于众多场合。
         此类工具包括 SAT 求解器、SMT 求解器和【模型检查器|Model Checker】。

       - 证明助理是混合式工具：它把证明构建中较为常规的部分自动化，较困难的部分则依赖
         人的指导。广泛使用的证明助理包括 Isabelle、Agda、Twelf、ACL2、PVS、F*、HOL4、
         Lean 以及 Rocq 等等。

    本课程围绕 Rocq 展开。Rocq 是一个自 1983 年起持续开发的证明助理，在研究界与工业界都
    吸引了庞大的用户群体。它为交互式地开发机器检验的形式化推理提供了丰富的环境。
    Rocq 系统的内核是一个简单的证明检查器，保证只会执行正确的推理步骤。在内核之上，
    Rocq 环境为开发证明提供了高层设施：庞大的常用定义与引理库、半自动构造复杂证明的强大
    策略，以及一种专用编程语言，用于为特定场景定义新的证明自动化策略。

    Rocq 已成为计算机科学与数学领域大量工作的关键支撑：

    - 作为编程语言的建模平台，Rocq 已成为研究人员描述和论证复杂语言定义的标准工具。
      例如，它被用来检验 JavaCard 平台的安全性，获得了最高等级的通用准则
      （Common Criteria）认证；也被用于 x86、LLVM 指令集以及 C 等编程语言的形式化规范。

    - 作为开发经形式化认证的软件与硬件的环境，Rocq 被用来构建 CompCert（一个经过完整
      验证的 C 优化编译器）和 CertiKOS（一个经过完整验证的虚拟机管理程序），
      用来证明涉及浮点数的精妙算法的正确性，并作为 CertiCrypt、FCF 和 SSProve 的基础，
      这几个框架用于证明密码学算法的安全性。它还被用来构建开源 RISC-V
      处理器架构的已验证实现。

    - 作为依值类型函数式编程的现实环境，Rocq 激发了许多创新。例如，
      霍尔类型论（Hoare Type Theory）把关于「前置条件」与「后置条件」的推理嵌入 Rocq，
      这是本课程稍后会讲到的【霍尔逻辑|Hoare Logic】的扩展。

    - 作为高阶逻辑的证明助理，Rocq 被用来验证数学中若干重要结果。例如，它能在证明中容纳
      复杂计算，这就使第一个经过形式化验证的四色定理证明成为可能。这个证明此前在数学界
      颇有争议，因为它需要用程序检验大量配置。而在 Rocq 的形式化中，一切都被检验，
      包括计算部分的正确性。最近，一项规模更大的工作用 Rocq 形式化了 Feit-Thompson
      定理，这是有限单群分类的第一个重大步骤。 *)

(* ================================================================= *)
(** ** 函数式编程 *)

(** 函数式编程一词有两层含义：它既指一组几乎可以在任何编程语言中使用的【习语|Idiom】，
    也指一族以这些习语为特色的编程语言，包括 Haskell、OCaml、Standard ML、F##、Scala、
    Scheme、Racket、Common Lisp、Clojure、Erlang、F* 以及 Rocq。

    函数式编程已经发展了几十年。它的根源可以追溯到 Church 在 1930 年代发明的 λ-演算，
    那远早于第一台电子计算机！但自 90 年代初以来，它在工业界的工程师和语言设计者中重新
    激起了浓厚兴趣，并在 Jane Street Capital、Microsoft、Facebook、Twitter 和 Ericsson
    等公司的高价值系统中扮演着关键角色。

    函数式编程最根本的信条是：计算应当尽可能【纯粹|Pure】，即执行过程唯一的效果应当是
    产生结果，而不应带有输入/输出、对可变变量的赋值、指针重定向之类的
    【副作用|Side Effects】。例如，【指令式|Imperative】的排序函数可能接收一个数字列表，
    通过重新排列指针来把列表排好序；而纯的排序函数则接收原来的列表，返回一个包含同样
    数字、但已排好序的新列表。

    这种编程风格的一大好处，是让程序更容易理解和论证。若对某个数据结构的每个操作都产生
    一个新结构，而旧结构保持完好，则无需担心该结构如何被共享，也无需担心程序某处的
    改动是否会破坏另一处所依赖的【不变式|Invariant】。在并发系统中，这些考虑尤为关键：
    线程之间共享的每一份可变状态，都是恶性缺陷的潜在来源。事实上，业界近年对函数式
    编程的兴趣，很大一部分正源于它在并发情形下行为更为简单。

    如今人们对函数式编程的兴奋还有另一个原因，与前一点相关：函数式程序往往比指令式程序
    更容易并行化，也更容易在物理上分布。若运行一个计算除了产生结果之外没有别的影响，
    则它在何处运行就无关紧要。同样，若一个数据结构从不被破坏性地修改，
    它就可以自由复制，跨核心、跨网络都无妨。事实上，【映射-归约|Map-Reduce】
    这一习语正是函数式编程的经典范例：它处于 Hadoop 之类大规模分布式查询处理器的核心，
    Google 也用它为整个互联网建立索引。

    对本课程而言，函数式编程还有一个重要的吸引力：它是连接逻辑与计算机科学的桥梁。
    事实上，Rocq 本身就可以看作一个虽小却极具表达力的函数式编程语言，再加上一套陈述和
    证明逻辑断言的工具。而且，细加考察就会发现，Rocq 的这两个侧面其实是同一套底层机制的
    不同面向，即【证明即程序|Proofs Are Programs】。 *)

(* ================================================================= *)
(** ** Rocq vs. Coq *)

(** 在 2025 年之前，Rocq 证明器被称为 Coq。根据其官方网页的说法：「『Coq』这个名字既指
    它所基于的基础系统构造演算（Calculus of Constructions，CoC），也指其创造者之一
    Thierry Coquand。此外，它还致敬了法国的国家象征：公鸡。新名称『the Rocq Prover』
    纪念的是 Inria Rocquencourt，即该证明器最初开发所在地。它也暗指神话中的巨鸟 Roc（或
    Rokh），象征力量，与公鸡也并非毫无关联。此外，这个名字传达出一种稳固感，
    它与音乐的意外联系更增添了几分悦耳的共鸣。」

    当前版本的《软件基础》仍处于过渡阶段，你会同时看到对 Coq 和 Rocq 的引用。 *)

(* ================================================================= *)
(** ** 扩展阅读 *)

(** 本书力求自成一体；不过，想要更深入地探讨特定主题的读者，可以在 [Postscript]
    一章中找到一些进一步阅读的建议。所有引用作品的文献信息见文件 [Bib]。 *)

(* ################################################################# *)
(** * 实践指南 *)

(* ================================================================= *)
(** ** 系统要求 *)

(** Rocq 可以在 Windows、Linux 和 macOS 上运行。
    本书中的文件已在 Rocq 9.0.0 上测试过。 *)

(* ----------------------------------------------------------------- *)
(** *** 推荐的安装方法：VSCode + Docker *)

(** 我们推荐用 Visual Studio Code 编辑器配合 Docker 虚拟化平台来编译 Rocq 脚本，
    无需另行安装 Rocq。大多数《软件基础》读者都适合采用这一方法。

    - 从 {https://www.docker.com/get-started/} 安装 Docker，或确认已有安装是最新版。

    - 确保 Docker 正在运行。

    - 从 {https://code.visualstudio.com} 安装 VSCode 并启动它。

    - 安装 VSCode 的 Dev Containers 扩展：
      {https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers}

      （注意，此扩展只能配合官方版本的 VSCode 使用，在 VsCodium 之类的 VSCode
      衍生版本上则无法工作。）

    - 下载随书提供的 [.tgz] 文件，为本卷建立一个目录。除每一章的 [.v] 文件外，
      这个目录还包含一个 [.devcontainer] 子目录，其中有给 VSCode 的说明，
      指出到哪里去找合适的 Docker 镜像；此外还有一个 [_CoqProject] 文件，它的存在会触发
      VSRocq 扩展。

    - 在 VSCode 中，用 [File > Open Folder] 打开新目录。VSCode 应当会询问你是否要在
      关联的 Docker 容器中运行该项目。（若未询问，则可按 F1 打开命令面板，
      运行命令「Dev Containers: Reopen in Container」。）

      这一步可能需要一些时间。

    - 检查 VSRocq 是否正常工作：双击左侧列表中的 [Basics.v]（打开的窗口中应当有一个
      闪烁的光标；若没有，在该窗口中点击一下即可选中），然后按几次 [alt+downarrow]
      （macOS 上为 [control+option+downarrow]）。你应当看到光标在文件中移动，
      光标上方的区域被高亮。

      - 若 VSRocq 不能工作并收到 [vsrocqtop] 未找到的报错，则可在容器中打开一个新终端
        （打开命令面板，运行命令「Terminal: Create New Terminal」即可），
        然后运行 [which vsrocqtop]。这条命令应当会打印出容器内 VSRocq 的安装路径。
        复制该路径，粘贴到 VSRocq 扩展设置中的「VSRocq: Path」文本框（在 VSCode 的
        VSRocq 扩展页面上点击齿轮图标即可打开这些设置），然后重新加载窗口。

    - 要查看还有哪些可用的按键绑定，按 F1 后输入 [Coq:]，或访问 VSRocq 的网页：
      {https://github.com/rocq-prover/vsrocq}。 *)

(* ================================================================= *)
(** ** 另一种安装方法 *)

(** 如果你更愿意，也有其他几种使用 Rocq 的方式。你需要：

    - 当前版本的 Rocq，可从 Rocq 主页（{https://rocq-prover.org/install}）获取。
      「Rocq Platform」为大多数人提供了最省事的安装体验，在 Windows 上尤其如此。

    - 一个与 Rocq 交互的 IDE。有几种选择：

        - _VsRocq_ 是 Visual Studio Code 的扩展，通过熟悉的 IDE 提供简洁的界面。
          这是推荐的默认选择。

          VsRocq 既可用作普通 IDE，也可与 Docker 结合（见下文），获得轻量级安装体验。

        - _Proof General_ 是基于 Emacs 的 IDE，已经习惯 Emacs 的用户往往更偏好它。
          它需要单独安装（用谷歌搜索「Proof General」即可；一般来说，
          你只需执行 [M-x package-list-packages]，然后从列表中选择 [proof-general] 包，
          按 [i] 键安装，再按 [x] 键执行）。

          要用好 Proof General，只需知道少数几个命令：

          - [C-c C-n]：把下一条命令发送给 Rocq。
          - [C-c C-u]：撤销（撤回）最近执行过的命令。
          - [C-c C-RET]：把光标位置之前的所有内容提交给 Rocq 处理。
          - [C-c C-.]：把光标移到 Rocq 已处理的最后一条命令的末尾。
          - [C-c .]：切换「自动终止符模式」。打开该模式后，只需输入一个句点就能把当前命令
            发送给 Rocq（通常你得先输入句点，再按 [C-c C-n]）。

          在 Emacs 中使用 Rocq 且乐于尝鲜的用户，还可以看看 [company-coq] 和
          [control-lock] 之类的扩展。

        - _RocqIDE_ 是一个更简单的独立 IDE。它随 Rocq Platform 一起分发，因此装好 Rocq
          之后应当就能使用。它也可以从头编译，但在某些平台上，这可能要额外安装 GUI
          库之类的软件包。

          喜欢 RocqIDE 的用户可以考虑在运行时关闭
          「asynchronous」和「error resilience」两个模式：

          coqide -async-proofs off \
                 -async-proofs-command-error-resilience off Foo.v &
*)

(* ================================================================= *)
(** ** 练习 *)

(** 每一章都包含大量习题。每道习题都标有「星级」，含义如下：

       - 一星：简单的习题，用来强调正文中的要点，对大多数读者而言只需一两分钟。
         养成遇到就做的习惯。

       - 二星：直截了当的习题（五到十分钟）。

       - 三星：需要动点脑筋的习题（十分钟到半小时）。

       - 四星和五星：更困难的习题（半小时以上）。

    在课堂上使用 SF 的教师应当注意，自动评分器会给较难的习题额外加分：

      1 star  = 1 point
      2 stars = 2 points
      3 stars = 3 points
      4 stars = 6 points
      5 stars = 10 points

    有些习题标为「进阶」，有些标为「可选」。只做非可选、非进阶的习题，就足以较好地覆盖
    核心内容。可选习题为关键概念提供一些额外练习，并引入某些读者可能感兴趣的次级主题。
    进阶习题则面向想要额外挑战、想更深入钻研材料的读者。

     请勿将习题解答公布在公开场合。
    《软件基础》既广泛用于自学，也广泛用于大学课程。若习题解答随手可得，
    则本书对课程的价值会大打折扣，而大学课程通常有计分的家庭作业。我们尤其请求读者：
    不要把习题解答张贴到任何能被搜索引擎找到的地方。 *)

(* ================================================================= *)
(** ** 下载 Rocq 文件 *)

(** 本书「发布版」的完整源代码（一组 Rocq 脚本和 HTML 文件）打包在一个 tar 文件中，
    可从 {https://softwarefoundations.cis.upenn.edu} 获取。

    本书中文版的源代码压缩包可从 {https://github.com/Rocq-zh/SF-zh} 获取。

    如果你在课堂上使用本书，教授可能会给你一份本地修改过的文件。此时应当使用那一份而非
    公开发布版，以便在本学期中获得所有本地更新。 *)

(* ================================================================= *)
(** ** 章节依赖 *)

(** 章节之间的依赖关系图，以及若干建议的学习路线，见文件
    [deps.html]。 *)

(* ================================================================= *)
(** ** 推荐的引用格式 *)

(** 如果你想在自己的作品中引用本卷，请按如下格式：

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
(** ** 样题 *)

(** 宾夕法尼亚大学多次开设的 CIS5000（「软件基础」）课程的试题汇编可在
    {https://www.seas.upenn.edu/~cis5000/current/exams/index.html} 找到。
    多年来书中的记号有所变动，但大多数题目仍与当前文本相关。 *)

(* ================================================================= *)
(** ** 课程视频 *)

(** 两门基于《逻辑基础》的暑期强化课程（属于 DeepSpec 暑期学校系列）的讲座视频可在
    {https://deepspec.org/event/dsss17} 和 {https://deepspec.org/event/dsss18/} 找到。
    2017 年的讲座开头画质较差，后面的讲座会好一些。 *)

(* ################################################################# *)
(** * 给授课教师与贡献者的说明 *)

(** 如果你打算在自己的教学中使用这些材料，或者正在用《软件基础》自学，并发现了一些想要
    补充或改进的地方，我们欢迎你的贡献！也诚挚邀请你加入 SF 的私有 git 仓库。

    为了让法律手续尽量简单，也为了万一将来需要调整许可条款、再许可等事项时有一个明确的
    责任方，我们要求所有贡献者（即所有能访问开发者仓库的人）按如下方式，
    把自己贡献的版权转让给相应的「记录作者」：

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

    要参与贡献，请给 Benjamin Pierce 发一封电子邮件，介绍一下自己，说明你打算如何使用
    这些材料，并在信中附上 (A) 上述版权转让文本和 (B) 你的 GitHub 用户名。

    我们会为你开通 git 仓库和开发者邮件列表的访问权限。在仓库中，
    你可以找到 [INSTRUCTORS] 和 [CONTRIBUTING] 两个文件，其中有进一步的说明。 *)

(* ################################################################# *)
(** * 译本 *)

(** 感谢翻译志愿者团队的努力，《软件基础》已有日文版，可在 {http://proofcafe.org/sf}
    阅读。中文译本也在进行中，你可以访问 {https://rocq-zh.github.io/SF-zh/} 预览，
    或加入 {https://github.com/Rocq-zh} 参与翻译并提交 Pull Request。 *)

(* ################################################################# *)
(** * 鸣谢 *)

(** 《软件基础》系列的开发得到【国家科学基金会|National Science Foundation】
    的部分资助，项目为 NSF Expeditions 资助 1521523 号《深度规范的科学》
    （The Science of Deep Specification）。 *)

(* 2026-12-03 20:26 *)
