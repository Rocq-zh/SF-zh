(** * Basic: 分离逻辑中的基本证明 *)

Set Implicit Arguments.
From SLF Require Import LibSepReference.
Import ProgramSyntax DemoPrograms.

Implicit Types n m : int.
Implicit Types p q : loc.

(* ################################################################# *)
(** * 初尝分离逻辑 *)

(** 本章通过示例概述【分离逻辑|Separation Logic】的基本特性。我们将使用一个分离逻辑框架
    对示例程序进行规约和验证，该框架的构造将在本课程中逐步展开。 *)

(* ================================================================= *)
(** ** 程序的解析 *)

(** 我们所讨论的程序均在 Rocq 中编写，并使用一套「自定义文法」，使代码读起来几乎与 OCaml
    代码无异。例如，考虑函数 [incr]，它将存储整数的可变单元的内容加一。用 OCaml 语法，
    该函数可定义为：

OCaml:

  let incr =
    fun p ->
      let n = !p in
      let m = n + 1 in
      p := m
*)

(** 在 Rocq 中，对应的程序如下所示。所定义的函数名为 [incr]，其类型为 [val]，该类型由框架
    定义。请注意，所有变量名都带有单引号前缀。这种写法可以避免程序变量与 Rocq 常量之间
    产生冲突。 *)

Definition incr : val :=
  <{ fun 'p =>
       let 'n = !'p in
       let 'm = 'n + 1 in
       'p := 'm }>.

(** 读者无需学习如何用这种自定义语法编写程序：本课程涉及的所有程序均已提供源码。 *)

(** 为简化框架实现与程序推理，我们在整个课程中作如下简化假设：程序均以【A-正规形式|A-Normal Form】
    编写，即所有中间表达式都必须通过 let 绑定命名。 *)

(* ================================================================= *)
(** ** 自增函数的规约 *)

(** [incr p] 的【规约|Specification】使用「分离逻辑三元组」表达，即形如 [triple t H Q]
    的谓词。此处的项 [t] 对应函数 [incr] 在实参 [p] 上的应用。我们可以用解析程序的自定义
    语法将其写作 [<{ incr p }>]。

    [H] 和 [Q] 分别对应【前置条件|Precondition】与【后置条件|Postcondition】，下文将详述。
    为提高可读性，我们习惯将前置条件和后置条件各占一行书写。 *)

Lemma triple_incr : forall (p:loc) (n:int),
  triple <{ incr p }>
    (p ~~> n)
    (fun _ => (p ~~> (n+1))).

(** 在上述规约中，[p] 表示【位置|Location】，即作为实参传给自增函数的引用单元在内存中的
    地址。位置在框架中的类型为 [loc]。

    前置条件写作 [p ~~> n]。这个分离逻辑谓词描述这样一个内存状态：位置 [p] 处的内容为值
    [n]。在本例中，[n] 代表一个整数值。

    操作 [incr p] 的行为是将位置 [p] 处单元的内容加一，从而将其更新为 [n+1]。因此，自增
    操作之后的内存状态由谓词 [p ~~> (n+1)] 描述。

    [incr p] 的返回值是单元值，不携带任何有用信息。在 [incr] 的规约中，后置条件形如
    [fun _ => ...]，表明无需为该单元返回值绑定名称。 *)

(** 规约的一般模式遵循以下结构：

    - 对函数实参进行量化，此处为变量 [p]。
    - 对用于描述输入状态的【幽灵变量|Ghost Variable】进行量化，此处为变量 [n]。
    - 将谓词 [triple] 应用于函数调用 [incr p]，此处即该三元组所规约的项。
    - 描述输入状态的前置条件，此处为谓词 [p ~~> n]。
    - 同时描述输出值与输出状态的后置条件。一般形式为 [fun r => H']，其中 [r] 命名结果，
      [H'] 描述终止状态。此处 [r] 仅为下划线，终止状态由 [p ~~> (n+1)] 描述。 *)

(** 注意，我们必须在 [p ~~> (n+1)] 中给 [n+1] 加上括号，否则 [p ~~> n+1] 会被解析为
    [(p ~~> n) + 1]。 *)

(* ================================================================= *)
(** ** 自增函数的验证 *)

(** 下一步是证明规约引理 [triple_incr]，以确立函数 [incr] 的行为规约。我们借助框架提供的
    【策略|Tactic】完成证明；由于这些策略的名称均以字母「x」开头，统称为「x-策略」。
    其中包括用于启动证明的 [xwp]、用于推理函数调用的 [xapp]，以及用于证明某状态描述蕴含
    另一状态描述的 [xsimpl]。 *)

Proof.
(** [xwp] 用于启动验证证明。 *)
  xwp.
(** 【证明义务|Proof Obligation】以自定义【记法|Notation】 [PRE H CODE F POST Q] 呈现。
    在 [CODE] 部分，读者应能大致辨认出 [incr] 的函数体。事实上，若忽略反引号，并将 [v]
    和 [v0] 经 alpha-重命名为 [n] 和 [m]，[CODE] 部分读起来就像：

      <[ Let n := App val_get p in
         Let m := App val_add n 1 in
         App val_set p ) ]>

    这与原始源码颇为相似，只是以一种特殊语法呈现，其含义将在 [WPgen] 章中阐明。 *)

(** 证明的其余部分本质上是对代码执行【符号执行|Symbolic Execution】。在每一步，不必通读
    整个证明义务，只需关注由 [PRE] 部分描述的当前状态（此处为 [p ~~> n]），以及 [CODE]
    部分的第一行（对应下一个待推理的操作）。此处涉及的每个操作均由策略 [xapp] 处理。 *)

(** 首先，对读取 [p] 的操作 [!p] 进行推理；该读操作返回值 [n]。 *)
  xapp.
(** 其次，对加法操作 [n+1] 进行推理。 *)
  xapp.
(** 第三，对更新操作 [p := n+1] 进行推理，从而将状态更新为 [p ~~> (n+1)]。 *)
  xapp.
(** 至此，证明义务形如 [H1 ==> H2]，要求我们检查终止状态与后置条件所声称的是否一致。
    我们调用策略 [xsimpl] 将其消除。 *)
  xsimpl.
Qed.

(** 至此我们完成了引理 [triple_incr] 的验证，为自增函数确立了形式化规约。在转向下一个
    函数之前，我们用下面的命令将引理 [triple_incr] 添加到名为 [triple] 的
    【提示数据库|Hint Database】中。日后验证包含 [incr] 调用的函数时，[xapp] 策略便能
    自动调用引理 [triple_incr]。 *)

#[global] Hint Resolve triple_incr : triple.

(** 为尽量减少规约中的语法噪声，我们利用了 Rocq 的【强制转换|Coercion】机制这一高级特性。
    具体而言，我们不再将规约写作 [triple <{ incr p }> ...]，而是直接写作
    [triple (incr p) ...]，即只使用圆括号。借助强制转换机制（详见 [Rules] 章），
    当 Rocq 看到「程序值」[incr] 被应用于实参 [p] 时，会自动将其解释为 [incr] 对 [p] 的
    「程序函数调用」。由此，自增函数的规约可写作如下形式。 *)

Lemma triple_incr' : forall (p:loc) (n:int),
  triple (incr p)
    (p ~~> n)
    (fun _ => (p ~~> (n+1))).
Proof.
  (* 此处可使用 [Set Printing Coercions.] 查看强制转换。 *)
  xwp. xapp. xapp. xapp. xsimpl.
Qed.

(** 隐式强制转换有时可能会令人略感困惑，但它大幅提升了规约的可读性，不用未免可惜。 *)

(** 读者或许好奇记法 [PRE H CODE F POST Q] 的含义，以及 x-策略背后做了什么。随着课程推进，
    一切都会水落石出。本章与下一章暂不展开这些底层解释，而是聚焦于概览分离逻辑的特性，并
    展示如何使用 x-策略验证程序。 *)

(* ================================================================= *)
(** ** 带返回值的函数 *)

(** 第二个例子是一个执行简单算术计算的函数。如下代码所示，该函数接收一个整数实参 [n]
    （属于 [Z]），先将 [a] 求值为 [n+1]，再将 [b] 求值为 [n-1]，最后返回两数之和 [a+b]。
    因此该函数始终返回 [2*n]。 *)

Definition example_let : val :=
  <{ fun 'n =>
      let 'a = 'n + 1 in
      let 'b = 'n - 1 in
      'a + 'b }>.

(** 其规约形如 [triple (example_let n) H (fun r => H')]，其中类型为 [val] 的 [r]
    表示输出值。

    前置条件 [H] 描述对输入状态所需做的假定。对于此函数，我们无需假定任何内容，因此写作
    [\[]] 表示空前置条件。程序在调用 [example_let] 之前可能已分配了数据，但该函数绝不会
    干扰这些先前分配的数据。

    后置条件描述函数所产生的结果。更准确地说，后置条件同时规约函数的返回值以及函数所分配、
    访问或更新的内存数据。函数 [example_let] 不与内存交互，因此后置条件可用空谓词 [\[]]
    描述。

    然而，若仅将后置条件写作 [fun (r:val) => \[]]，则对调用 [example_let] 产生的输出值
    [r] 未作任何说明。相反，我们希望规约结果 [r] 等于 [2*n]。为此，我们将后置条件写作
    [fun r => \[r = 2*n]]。此处使用了谓词形式 [\[P]]，它允许在前置条件和后置条件中嵌入
    类型为 [Prop] 的【纯事实|Pure Fact】。

    等式 [r = 2*n] 实际上解析为 [r = val_int (2*n)]，其中 [val_int] 是一个强制转换，
    将整数值 [2*n] 转换为编程语言中对应的 [val] 类型整数值。若你不熟悉强制转换，忽略
    上一句即可。 *)

Lemma triple_example_let : forall (n:int),
  triple (example_let n)
    \[]
    (fun r => \[r = 2*n]).

(** 证明脚本与前例十分相似：[xwp] 启动证明，[xapp] 执行符号执行，[xsimpl] 化简
    【蕴含式|Entailment】。最后，我们需要验证计算出的表达式 [(n + 1) + (n - 1)] 等于
    所规约的结果 [2*n]。为证明该等式，我们调用 TLC 库提供的策略 [math]。回想前言所述，
    本课程借助 TLC 获得更强的定义与策略。（技术上讲，[math] 是标准 Rocq 策略 [lia] 的
    封装；需要这层封装是因为 TLC 对算术不等式采用了与 Rocq 标准库不同的定义。） *)

Proof.
  xwp. xapp. xapp. xapp. xsimpl. math.
Qed.

(** **** 练习： 1 star，高级，特别有用 (triple_quadruple) *)

(** 考虑函数 [quadruple]，它接收一个整数 [n] 并返回其四倍，即值 [4*n]。 *)

Definition quadruple : val :=
  <{ fun 'n =>
       let 'm = 'n + 'n in
       'm + 'm }>.

(** 仿照前例的证明模式，规约并验证函数 [quadruple]，以表达它返回 [4*n]。 *)

(* 在这里填写 *)

(** [] *)

(** **** 练习： 2 stars，高级，特别有用 (triple_inplace_double) *)

(** 考虑函数 [inplace_double]，它接收一个指向整数的引用，读取其内容，然后将其内容更新为
    原值的两倍。 *)

Definition inplace_double : val :=
  <{ fun 'p =>
       let 'n = !'p in
       let 'm = 'n + 'n in
       'p := 'm }>.

(** 仿照第一个示例 [triple_incr] 的模式，规约并验证函数 [inplace_double]。 *)

(* 在这里填写 *)

(** [] *)

(** 从此处起，我们改用命令 [Proof using] 引入证明，而非仅写 [Proof]。写作 [Proof using.]
    会告知 Rocq，该引理的证明除引理陈述类型检查所涉及的节变量外，不依赖其他节变量。
    [Proof using.] 使 Rocq 在传入 [-vos] 标志时能够并行编译证明。详见文档中的
    「Need for Proof using」一节：
    https://rocq-prover.org/doc/V9.1.0/refman/practical-tools/coq-commands.html *)

(* ################################################################# *)
(** * 分离逻辑算子 *)

(* ================================================================= *)
(** ** 对两个引用执行自增 *)

(** 考虑以下函数，它接收两个引用单元的地址，并将两者都加一。 *)

Definition incr_two : val :=
  <{ fun 'p 'q =>
       incr 'p;
       incr 'q }>.

(** 该函数的规约形如 [triple (incr_two p q) H (fun _ => H')]，其中下划线再次表示单元
    返回值。

    前置条件描述两个引用单元：[p ~~> n] 和 [q ~~> m]。为断言这两个单元彼此不同，我们用
    算子 [\*] 将它们的描述隔开。因此，前置条件为 [(p ~~> n) \* (q ~~> m)]，或简记为
    [p ~~> n \* q ~~> m]。算子 [\*] 称为分离逻辑的【分离合取|Separating Conjunction】，
    也称「星号」算子。

    后置条件以类似方式描述终止状态，即 [p ~~> (n+1) \* q ~~> (m+1)]。该谓词反映了两个
    引用的内容均增加了 1。

    因此，[incr_two] 的规约三元组如下。 *)

Lemma triple_incr_two : forall (p q:loc) (n m:int),
  triple (incr_two p q)
    (p ~~> n \* q ~~> m)
    (fun _ => p ~~> (n+1) \* q ~~> (m+1)).
Proof using.
  xwp. xapp. xapp. xsimpl.
Qed.

(** 本章稍后会用到函数 [incr_two]，因此我们将规约 [triple_incr_two] 注册到 [triple]
    数据库中。 *)

#[global] Hint Resolve triple_incr_two : triple.

(** 诸如 [p ~~> n]、[\[]] 或 [H1 \* H2] 之类的分离逻辑表达式称为【堆谓词|Heap Predicate】，
    因为它们对应于关于【堆|Heap】（即内存状态）的谓词。 *)

(* ================================================================= *)
(** ** 别名实参 *)

(** 规约 [triple_incr_two] 【仅】在传入的两个实参对应不同引用单元时描述函数 [incr_two]
    的调用行为，对形如 [incr_two p p] 的调用则只字未提。事实上，在分离逻辑中，由 [p ~~> n]
    描述的状态无法与由 [p ~~> n \* p ~~> n] 描述的状态相匹配，因为星号算子要求其操作数
    对应于互不相交的状态片段。

    若我们仍试图利用 [triple_incr_two] 对形如 [incr_two p p] 的调用（即带有【别名|Alias】
    实参的调用）进行推理，会发生什么？让我们通过执行此类调用的操作 [aliased_call p]
    一探究竟。 *)

Definition aliased_call : val :=
  <{ fun 'p =>
       incr_two 'p 'p }>.

(** 调用 [aliased_call p] 会将 [p] 的内容增加 [2]。该性质可规约如下。 *)

Lemma triple_aliased_call : forall (p:loc) (n:int),
  triple (aliased_call p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).

(** 若我们尝试证明，就会卡住。策略 [xapp] 通过生成形如 [\[] ==> (p ~~> ?m) \* _] 的
    证明义务来报告失败。该证明义务要求我们证明：从空堆谓词状态出发，可以提取出描述位置
    [p] 处某个整数内容 [?m] 的堆谓词 [p ~~> ?m]。 *)

Proof using.
  xwp. xapp.
Abort.

(** 一方面，当 [q = p] 时，规约 [triple_incr_two] 的前置条件要求提供
    [p ~~> ?n \* p ~~> ?m]。另一方面，当前状态被描述为 [p ~~> n]。在尝试匹配两者时，
    内部化简策略 [xsimpl] 能够从两个表达式中消去一次 [p ~~> n]，但随后还需将空堆谓词
    [\[]] 与 [(p ~~> ?m)] 相匹配。问题在于，规约 [triple_incr_two] 是专门针对
    「非别名」引用制定的。 *)

(** 一种做法是为函数 [incr_two] 陈述并证明另一条规约，以涵盖别名实参的情形。这条替代规约
    的前置条件只提及单个引用 [p ~~> n]，其后置条件断言该引用的内容增加了 2。这条替代规约的
    陈述与证明如下。 *)

Lemma triple_incr_two_aliased : forall (p:loc) (n:int),
  triple (incr_two p p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp. xapp. xapp. xsimpl. math.
Qed.

(** 借助 [incr_two] 的这条替代规约，我们便能证明函数 [aliased_call] 的规约。为了指示
    策略 [xapp] 不要调用已为 [incr_two] 注册的引理 [triple_incr_two]，而是改用引理
    [triple_incr_two_aliased]，我们将该引理作为显式实参传给 [xapp]，写作
    [xapp triple_incr_two_aliased]。 *)

Lemma triple_aliased_call : forall (p:loc) (n:int),
  triple (aliased_call p)
    (p ~~> n)
    (fun _ => p ~~> (n+2)).
Proof using.
  xwp. xapp triple_incr_two_aliased. xsimpl.
Qed.

(** 退一步看，同一个函数需要依据实参是否互为别名而给出两条不同的规约，或许多少有些令人
    遗憾。分离逻辑确实提供了一些高级特性，允许用单条规约同时处理这两种情况。但对于如此
    简单的函数，直接分别陈述并证明两条规约反而最为省事。 *)

(* ================================================================= *)
(** ** 接收两个引用但只自增其中一个的函数 *)

(** 考虑以下函数，它接收两个引用单元的地址，但只将第一个加一。该函数的有趣之处恰恰在于
    它对第二个实参什么也没做。 *)

Definition incr_first : val :=
  <{ fun 'p 'q =>
       incr 'p }>.

(** 我们可以将此函数规约为：输入状态为 [p ~~> n \* q ~~> m]，输出状态为
    [p ~~> (n+1) \* q ~~> m]。形式化如下： *)

Lemma triple_incr_first : forall (p q:loc) (n m:int),
  triple (incr_first p q)
    (p ~~> n \* q ~~> m)
    (fun _ => p ~~> (n+1) \* q ~~> m).
Proof using.
  xwp. xapp. xsimpl.
Qed.

(** 第二个引用在函数执行过程中完全不起作用。因此，我们同样可以考虑一条只提及第一个引用的
    规约。 *)

Lemma triple_incr_first' : forall (p q:loc) (n:int),
  triple (incr_first p q)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).
Proof using.
  xwp. xapp. xsimpl.
Qed.

(** 有趣的是，提及两个引用的规约 [triple_incr_first] 可以从只提及第一个引用的规约
    [triple_incr_first'] 推导出来。要证明这一蕴含关系，只需以 [triple_incr_first'] 为
    实参调用策略 [xapp] 即可。 *)

Lemma triple_incr_first_derived : forall (p q:loc) (n m:int),
  triple (incr_first p q)
    (p ~~> n \* q ~~> m)
    (fun _ => p ~~> (n+1) \* q ~~> m).
Proof using.
  intros. xapp triple_incr_first'. xsimpl.
Qed.

(** 更一般地，在分离逻辑中，若一条规约三元组成立，则在前置条件和后置条件中同时加上相同的
    堆谓词后，该三元组依然成立。这就是【框架|Frame】原理，是一项关键的模块化特性，我们
    将在课程后续再次回到这一主题。 *)

(* ================================================================= *)
(** ** 从一个引用转移到另一个引用 *)

(** 考虑如下代码所示的 [transfer] 函数。请记住，为了简化本课程所用框架的实现，我们需要以
    A-正规形式编写代码，为每个中间结果命名。 *)

Definition transfer : val :=
  <{ fun 'p 'q =>
       let 'n = !'p in
       let 'm = !'q in
       let 's = 'n + 'm in
       'p := 's;
       'q := 0 }>.

(** **** 练习： 1 star，高级，特别有用 (triple_transfer)

    陈述并证明名为 [triple_transfer] 的引理，规约 [p] 与 [q] 表示两个不同引用时
    [transfer p q] 的行为。 *)

(* 在这里填写 *)

(** [] *)

(** **** 练习： 1 star，高级，特别有用 (triple_transfer_aliased)

    陈述并证明名为 [triple_transfer_aliased] 的引理，规约 [transfer] 两次应用于同一实参
    时的行为。其形式应为 [triple (transfer p p) _ _]。 *)

(* 在这里填写 *)

(** [] *)

(* ================================================================= *)
(** ** 分配的规约 *)

(** 考虑操作 [ref v]，它分配一个内容为 [v] 的内存单元。如何用三元组规约这一操作？
    该三元组的前置条件应为空堆谓词 [\[]]，因为分配操作可以在空状态中执行。后置条件应
    断言输出值是一个指针 [p]，且终止状态由 [p ~~> v] 描述。

    我们可能会想把后置条件写作 [fun p => p ~~> v]。然而，这样的三元组是非良型的，因为
    三元组的后置条件必须是关于框架中 [val] 类型值的谓词，而此处的 [p] 是类型为 [loc]
    的地址。因此，我们需要将后置条件写作 [fun (r:val) => H']，其中 [r] 表示结果值，并
    以某种方式断言 [r] 正是对应于位置 [p] 的值。这个值写作 [val_loc p]，其中 [val_loc]
    是将位置注入程序值文法的构造子。

    为了形式化地量化变量 [p]，我们使用堆谓词的【存在量词|Existential Quantifier】，写作
    [\exists]。因此，[ref v] 正确的后置条件是
    [fun r => \exists (p:loc), \[r = val_loc p] \* (p ~~> v)]。[ref] 规约的完整陈述
    如下所示。它以 [Parameter] 而非 [Lemma] 引入，因为这一原始操作的规约证明将推迟到
    [Rules] 章中给出。 *)

Parameter triple_ref : forall (v:val),
  triple <{ ref v }>
    \[]
    (fun r => \exists p, \[r = val_loc p] \* p ~~> v).

(** 每当函数返回指针时，都会出现 [fun r => \exists p, \[r = val_loc p] \* H)] 这一模式。
    为使这一常见模式更简洁，我们引入专用记法：[funloc p => H]。 *)

Notation "'funloc' p '=>' H" :=
  (fun (r:val) => \exists p, \[r = val_loc p] \* H)
  (at level 200, p name, format "'funloc'  p  '=>'  H").

(** 使用该记法，规约 [triple_ref] 可以更简洁地改写为： *)

Parameter triple_ref' : forall (v:val),
  triple <{ ref v }>
    \[]
    (funloc p => p ~~> v).

(** CFML 工具采用了与本课程类似的技术，并利用类型类将记法 [funloc] 推广到所有返回类型。
    此处为避免类型类带来的技术复杂性，我们不采用通用表述，而是专门使用适用于返回类型为
    位置时的 [funloc] 记法。对于其他类型，我们可以显式量化结果值。 *)

(* ================================================================= *)
(** ** 分配内容更大的引用 *)

(** 考虑函数 [ref_greater]，它以内容为 [n] 的内存单元地址 [p] 为实参，分配一个内容为
    [n+1] 的新内存单元，并返回该新单元的地址。 *)

Definition ref_greater : val :=
  <{ fun 'p =>
       let 'n = !'p in
       let 'm = 'n + 1 in
       ref 'm }>.

(** [ref_greater] 的前置条件断言存在单元 [p ~~> n]。后置条件断言存在两个单元 [p ~~> n]
    和 [q ~~> (n+1)]，其中 [q] 表示函数返回的位置。因此，后置条件写作
    [funloc q => p ~~> n \* q ~~> (n+1)]，它是
    [fun (r:val) => \exists q, \[r = val_loc q] \* p ~~> n \* q ~~> (n+1)] 的简写。
    在下面的证明中，请注意操作 [ref] 显示为 [val_ref]，因为这是该操作在内部抽象语法树中
    的名称。 *)

Lemma triple_ref_greater : forall (p:loc) (n:int),
  triple (ref_greater p)
    (p ~~> n)
    (funloc q => p ~~> n \* q ~~> (n+1)).
Proof using.
  xwp. xapp. xapp. xapp. intros q. xsimpl. auto.
Qed.

(** **** 练习： 2 stars，高级，特别有用 (triple_ref_greater_abstract)

    为函数 [ref_greater] 陈述另一条规约：其后置条件不暴露新引用 [q] 的具体内容，而仅
    断言它大于 [p] 的内容。为此，在后置条件中引入一个存在量化的变量 [m]，满足 [m > n]。
    这条名为 [triple_ref_greater_abstract] 的新规约应仿照 [triple_incr_first_derived]
    的证明模式，从 [triple_ref_greater] 推导得出。

    提示：记住记法 [\[P]] 可将 Rocq 命题注入分离逻辑谓词语言。 *)

(* 在这里填写 *)

(** [] *)

(* ================================================================= *)
(** ** 框架规则在分配操作上的威力 *)

(** 回顾规约 [triple_ref']，它描述了在位置 [p] 处分配内容为 [v] 的内存单元的行为。

  Parameter triple_ref' : forall (v:val),
    triple <{ ref v }>
      \[]
      (funloc p => p ~~> v).
*)

(** 根据前言中介绍的【框架规则|Frame Rule】，若我们在前置条件和后置条件中同时扩展一个
    堆谓词，上述规约依然成立。例如，考虑用谓词 [p' ~~> v'] 扩展前置条件。由此，我们
    推导出如下引理：它描述了从已包含位置 [p'] 处已分配单元的状态出发，在位置 [p] 处分配
    单元的行为。 *)

Parameter triple_ref_with_frame : forall (p':loc) (v':val) (v:val),
  triple <{ ref v }>
    (p' ~~> v')
    (funloc p => p ~~> v \* p' ~~> v').

(** 出现在上述后置条件中的分离合取刻画了位置 [p] 与 [p'] 互不相同这一事实。如本例所示，
    框架规则间接地刻画了「任何新分配的数据都与任何先前已有的数据互不相同」这一性质。
    该性质看似显而易见，但在分离逻辑诞生之前的程序验证研究中却极难刻画。 *)

(* ================================================================= *)
(** ** 分离逻辑中的释放 *)

(** 分离逻辑在最简单的形式下强制要求每一份已分配的数据最终都要被【释放|Deallocation】。
    但 OCaml 是配备了【垃圾回收器|Garbage Collector】的编程语言：程序中不包含显式释放操作。

    因此，具体而言，若我们考虑一个分配了引用的 OCaml 程序，且该引用未在后置条件中描述，
    证明便会卡住。下面我们来看看证明会如何卡住，以及有哪些应对办法。 *)

(** 首先，考虑如下函数。该函数计算整数 [n] 的后继，但借助了一个引用：先将 [n] 存入引用
    单元，再将该引用加一，最后返回该引用的新内容。 *)

Definition succ_using_incr_attempt :=
  <{ fun 'n =>
       let 'p = ref 'n in
       incr 'p;
       ! 'p }>.

(** 对该函数的调用可以用空前置条件和断言最终结果等于 [n+1] 的后置条件来规约。后置条件
    没有理由提及函数内部使用的引用。但在尝试证明该规约时，我们会在最后一步卡住。 *)

Lemma triple_succ_using_incr_attempt : forall (n:int),
  triple (succ_using_incr_attempt n)
    \[]
    (fun r => \[r = n+1]).
Proof using.
  xwp. xapp. intros p. xapp. xapp. xsimpl. { auto. }
Abort.

(** 我们卡在了不可证明的蕴含式 [p ~~> (n+1) ==> \[]] 上，其左侧描述含有一个引用的状态，
    右侧描述空状态。有三种办法可以绕过这一问题。 *)

(** 第一种办法是扩展后置条件，将引用 [p] 的存在纳入其中。这会得到一条可证明的规约。 *)

Lemma triple_succ_using_incr_attempt' : forall (n:int),
  triple (succ_using_incr_attempt n)
    \[]
    (fun r => \[r = n+1] \* \exists p, (p ~~> (n+1))).
Proof using.
  xwp. xapp. intros p. xapp. xapp. xsimpl. { auto. }
Qed.

(** 然而，尽管上述规约可以证明，却相当不尽如人意。后置条件 [\exists p, p ~~> (n+1)] 对
    函数调用者毫无用处。更糟糕的是，调用者自身的堆谓词会被 [\exists p, p ~~> (n+1)]
    污染，且无法丢弃这个谓词。 *)

(** 第二种办法是修改代码，加入显式释放操作 [free p] 以释放该引用。尽管 OCaml 中并不存在
    这一操作，我们仍不妨假定它的存在，以展示分离逻辑如何支持对显式释放进行推理。 *)

Definition succ_using_incr :=
  <{ fun 'n =>
       let 'p = ref 'n in
       incr 'p;
       let 'x = !'p in
       free 'p;
       'x }>.

(** 我们可以针对预期后置条件 [fun r => \[r = n+1]] 证明该程序的正确性，而无需提及 [p]。
    在下面的证明中，关键一步是最后一次调用 [xapp]，用于对消耗堆谓词 [p ~~> _] 的操作
    [free p] 进行推理。在证明的最后一步，我们调用策略 [xval] 对返回值进行推理。当应用于
    由值 [v] 构成的代码段、前置条件 [H] 和后置条件 [Q] 时，[xval] 将目标转化为
    [H ==> Q v]，即断言对于当前返回值，当前状态与后置条件所描述的状态相符。 *)

Lemma triple_succ_using_incr : forall n,
  triple (succ_using_incr n)
    \[]
    (fun r => \[r = n+1]).
Proof using.
  xwp. xapp. intros p. xapp. xapp.
  xapp. (* 对调用 [free p] 进行推理 *)
  xval. (* 对名为 [r] 的返回值进行推理 *)
  xsimpl. auto.
Qed.

(** 处理【垃圾回收|Garbage Collection】的第三种办法是采用推广版的分离逻辑，允许在证明的
    任意时刻从当前状态自由丢弃特定类别的堆谓词。这一变体将在 [Affine] 章中介绍。
    目前，我们继续假定语言配备了 [free]。 *)

(* ================================================================= *)
(** ** 读取并释放引用 *)

(** 函数 [get_and_free] 接收引用单元的地址 [p] 作为实参，读取该单元的内容，释放该单元，
    并返回其内容。 *)

Definition get_and_free : val :=
  <{ fun 'p =>
      let 'v = ! 'p in
      free 'p;
      'v }>.

(** **** 练习： 2 stars，标准，特别有用 (triple_get_and_free)

    证明函数 [get_and_free] 的正确性。 *)

Lemma triple_get_and_free : forall p v,
  triple (get_and_free p)
    (p ~~> v)
    (fun r => \[r = v]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

#[global] Hint Resolve triple_get_and_free : triple.

(* ================================================================= *)
(** ** 非确定性：规约随机输出值 *)

(** 给定正整数 [n]，原始操作 [val_rand n] 返回区间 [0]（含）到 [n]（不含）内的整数。
    该操作可由以下三元组规约，断言输出值 [r] 是一个满足 [0 <= m < n] 的整数 [m]。 *)

Parameter triple_rand : forall n,
  n > 0 ->
  triple (val_rand n)
    \[]
    (fun r => \exists m, \[r = val_int m] \* \[0 <= m < n]).

(** 考虑函数 [two_dice]，它模拟掷两枚骰子并返回点数之和。 *)

Definition two_dice : val :=
  <{ fun 'u =>
      let 'n1 = val_rand 6 in
      let 'n2 = val_rand 6 in
      let 's = 'n1 + 'n2 in
      's + 2 }>.

(** **** 练习： 2 stars，标准，可选 (triple_two_dice)

    证明函数 [two_dice] 的正确性。提示：需要使用 [xapp triple_rand]，因为 [xapp] 无法
    自动消除附加条件 [n > 0]。使用 [math] 处理算术证明义务。 *)

Lemma triple_two_dice :
  triple <{ two_dice () }>
    \[]
    (fun r => \exists n, \[r = val_int n] \* \[2 <= n <= 12]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 递归函数 *)

(* ###########################################LeadingDash################ *)
(* ================================================================= *)
(** ** 数学阶乘函数的公理化 *)

(** 下一个例子是计算【阶乘|Factorial】函数的程序。为规约此函数，我们考虑数学阶乘函数在
    Rocq 中的公理化，命名为 [facto]。我们将该公理化封装在一个模块中，以便日后在其他文件
    中引用。 *)

Module Facto.

Parameter facto : int -> int.

(** [0] 和 [1] 的阶乘等于 [1]，而对 [n > 1]，[n] 的阶乘等于 [n * facto (n-1)]。
    注意，我们有意不对 [facto] 在负实参上的取值作任何规定。 *)

Parameter facto_init : forall n,
  0 <= n <= 1 ->
  facto n = 1.

Parameter facto_step : forall n,
  n >= 1 ->
  facto n = n * (facto (n-1)).

(** 有时化简形如 [facto (n+1)] 的表达式更为方便，如下引理所示。 *)

Lemma facto_succ : forall i,
  i >= 0 ->
  facto (i + 1) = (i + 1) * facto i.
Proof using.
  introv Hi. rewrite (@facto_step (i+1)). f_equal. f_equal. math. math.
Qed.

End Facto.

Import Facto.

(* ================================================================= *)
(** ** 无状态的偏递归函数 *)

(** 作为热身，我们先考虑一个不涉及任何可变状态的递归函数。程序函数 [factorec] 计算其实参
    的阶乘，即实现逻辑函数 [facto]。

OCaml:

    let rec factorec n =
      if n <= 1
        then 1
        else n * factorec (n-1)

    对应的 A-正规形式代码略微冗长一些。 *)

Definition factorec : val :=
  <{ fix 'f 'n =>
       let 'b = 'n <= 1 in
       if 'b
         then 1
         else let 'x = 'n - 1 in
              let 'y = 'f 'x in
              'n * 'y }>.

(** 调用 [factorec n] 可规约如下：

    - 初始状态为空，
    - 终止状态为空，
    - 当 [n >= 0] 时，结果值 [r] 满足 [r = facto n]。

    对于 [n < 0] 的情形，我们有两种选择：

    - 要么显式规约此时结果为 [1]，
    - 要么通过要求 [n >= 0] 排除这种可能。

    我们采用第二种做法，以演示【偏函数|Partial Function】的规约方式。

    表达约束 [n >= 0] 有两种方式：

    - 要么将前置条件设为 [\[n >= 0]]，
    - 要么使用空前置条件 [\[]]，并在三元组之前加上假设 [(n >= 0) -> _]。

    两种表述在形式上等价，但我们偏好第二种，它通常既能提高规约的可读性，又能使证明脚本
    更简洁。按照这种风格，[factorec] 的规约陈述如下。 *)

Lemma triple_factorec : forall n,
  n >= 0 ->
  triple (factorec n)
    \[]
    (fun r => \[r = facto n]).

(** 一般而言，我们利用强归纳原理（即【良基归纳|Well-Founded Induction】）来证明递归函数
    的规约：它允许我们在证明规约的过程中，假定该规约对任意「更小的输入」已经成立。用于
    界定一个输入是否小于另一个输入的（良基）序关系由用户指定。在当前的 [factorec] 示例中，
    我们使用【良基关系|Well-Founded Relation】 [downto 0]，其中 [downto 0 m n] 断言
    [0 <= m < n]。

    下面我们逐步剖析证明脚本，看看如何建立归纳、如何利用它对递归调用进行推理，以及如何
    论证递归调用是在更小的输入上进行的。 *)

Proof using.
(** 我们对 [n] 建立归纳证明，以获得用于递归调用的【归纳假设|Induction Hypothesis】。
    TLC 库提供的策略 [induction_wf] 有助于建立良基归纳。其用法为
    [induction_wf IH: R x]，其中 [R] 表示良基关系，[x] 是变量名，[IH] 是赋予归纳假设
    的名称。 *)
  intros n. induction_wf IH: (downto 0) n.
(** 观察归纳假设 [IH]。如下一步所示展开 [downto] 后可见，该假设断言：给定当前实参 [n]，
    对任意满足 [0 <= m < n] 的 [m]，均可利用 [factorec] 的规约。 *)
  unfold downto in IH. (* 可选

    随后即可开始交互式验证证明。 *)
  intros Hn. xwp.
(** 对布尔条件 [n <= 1] 的求值进行推理。 *)
  xapp.
(** 源程序中 [n <= 1] 的求值结果由布尔值 [isTrue (n <= 1)] 描述，它出现在 [CODE] 部分
    的 [Ifval] 之后。操作 [isTrue] 由 TLC 库提供，是从 [Prop] 到 [bool] 的转换函数。
    使用这种（借助经典逻辑的）转换函数，极大简化了调用 [xapp] 后自动执行替换的过程。

    接下来对测试 [n <= 1] 执行【分类讨论|Case Analysis】。 *)
  xif.
(** 由此产生两种情况。

    在「then」分支中，可以假定 [n <= 1]。 *)
  { intros C.
(** 此处返回值为 [1]。 *)
    xval. xsimpl.
(** 验证当 [n <= 1] 时 [1 = facto n]。 *)
    rewrite facto_init. math. math. }
(** 在「else」分支中，可以假定 [n > 1]。 *)
  { intros C.
(** 对 [n-1] 的求值进行推理。 *)
    xapp.
(** 对递归调用进行推理，隐式地对 [n-1] 利用归纳假设 [IH]。 *)
    xapp.
(** 论证递归调用的实参确实小于当前实参，即小于 [n] 的非负整数。 *)
    { math. }
(** 论证递归调用的实参也如规约所要求的那样非负。 *)
    { math. }
(** 对乘法 [n * facto(n-1)] 进行推理。 *)
    xapp.
(** 验证 [n * facto (n-1)] 与 [facto n] 一致。 *)
    xsimpl. rewrite (@facto_step n). math. math. }
Qed.

(** 至此完成了第一个递归函数的证明。稍后，我们将研究阶乘函数指令式实现的证明。 *)

(* ================================================================= *)
(** ** 带状态的递归函数 *)

(** 下面我们处理一个涉及可变状态的递归函数。函数 [repeat_incr p m] 会调用 [incr p]
    共 [m] 次，其中假定 [m] 为非负整数。

OCaml:

    let rec repeat_incr p m =
      if m > 0 then (
        incr p;
        repeat_incr p (m - 1)
      )
*)

(** 在程序的【具体语法|Concrete Syntax】中，不带「else」分支的条件语句写作
    [if t1 then t2 end]。关键字 [end] 避免了该结构后接分号时产生歧义。 *)

Definition repeat_incr : val :=
  <{ fix 'f 'p 'm =>
       let 'b = 'm > 0 in
       if 'b then
         incr 'p;
         let 'x = 'm - 1 in
         'f 'p 'x
       end }>.

(** [repeat_incr p] 的规约要求初始状态包含一个内容为整数 [n] 的引用 [p]，即
    [p ~~> n]。其后置条件断言结果状态为 [p ~~> (n+m)]，即将引用 [p] 自增 [m] 次后的
    结果。注意，该后置条件仅在假定 [m >= 0] 时成立。 *)

Lemma triple_repeat_incr : forall (m n:int) (p:loc),
  m >= 0 ->
  triple (repeat_incr p m)
    (p ~~> n)
    (fun _ => p ~~> (n + m)).

(** **** 练习： 2 stars，标准，特别有用 (triple_repeat_incr)

    仿照 [triple_factorec'] 的证明模板，证明函数 [repeat_incr] 的规约。

    提示：以 [intros m. induction_wf IH: ...] 开始证明，不要先引入 [n] 或 [p]，
    否则得到的归纳原理过弱。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 在先前的递归函数示例中，归纳总是对规约中第一个量化的实参进行。当递减实参不是第一个
    时，需要额外操作，将归纳过程中可能变化的变量重新泛化回目标中。以下示例演示了如何
    处理这种情形。 *)

Lemma triple_repeat_incr' : forall (p:loc) (n m:int),
  m >= 0 ->
  triple (repeat_incr p m)
    (p ~~> n)
    (fun _ => p ~~> (n + m)).
Proof using.
(** 首先，引入所有变量与假设。 *)
  intros p n m Hm.
(** 接下来，使用 TLC 策略 [gen]（类似于 Rocq 策略 [revert] 和 [dependent generalize]），
    泛化在递归过程中并非恒定的变量和假设。 *)
  gen n Hm.
(** 然后建立归纳。 *)
  induction_wf IH: (downto 0) m. unfold downto in IH.
(** 最后，重新引入被泛化的假设。 *)
  intros.
(** 证明的其余部分与先前完全相同。 *)
Abort.

(* ================================================================= *)
(** ** 尝试证明错误的规约 *)

(** 我们为 [repeat_incr p m] 确立了带有假设 [m >= 0] 的规约，但若省略该假设会怎样？
    证明会在哪一步卡住？届时会得到什么反馈？

    显然，我们预期在 [m < 0] 时证明会卡住。事实上，此时调用 [repeat_incr p m] 会立即
    终止，因此终止状态与初始状态同为 [p ~~> n]，与声称的后置条件 [p ~~> (n + m)] 不符。
    让我们看看引理 [triple_repeat_incr] 的证明是如何中断的。 *)

Lemma triple_repeat_incr_incorrect : forall (p:loc) (n m:int),
  triple (repeat_incr p m)
    (p ~~> n)
    (fun _ => p ~~> (n + m)).
Proof using.
  intros. gen n. induction_wf IH: (downto 0) m. unfold downto in IH.
  intros. xwp. xapp. xif; intros C.
  { (* 在「then」分支中：[m > 0] *)
    xapp. xapp. xapp. { math. } xsimpl. math. }
  { (* 在「else」分支中：[m <= 0] *)
    xval.
(** 至此，我们需要论证当前状态 [p ~~> n] 符合后置条件 [p ~~> (n + m)]，这归结为证明
    [n = n + m]。 *)
    xsimpl.
Abort.

(** 当规约包含假设 [m >= 0] 时，我们能够证明该等式，因为处于 else 分支意味着 [m <= 0]，
    从而 [m = 0]。但缺少假设 [m >= 0] 时，[m] 的值完全可能是负数。此时等式 [n = n + m]
    不可证明。对用户而言，证明义务 [(m <= 0) -> (n = n + m)] 给出了非常明确的提示：
    代码或规约未能妥善处理 [m < 0] 的情形。

    至此结束我们尝试证明错误规约的示例。 *)

(** [repeat_incr] 存在一条不约束 [m] 的成立规约：它规定无论 [m] 取何值，状态都从
    [p ~~> n] 演变为 [p ~~> (n + max 0 m)]。对应的证明脚本利用了函数 [max] 的两条
    特征性质。 *)

Lemma max_l : forall n m,
  n >= m ->
  max n m = n.
Proof using. intros. unfold max. case_if; math. Qed.

Lemma max_r : forall n m,
  n <= m ->
  max n m = m.
Proof using. intros. unfold max. case_if; math. Qed.

(** 以下是函数 [repeat_incr] 最通用的规约。 *)

(** **** 练习： 2 stars，标准，可选 (triple_repeat_incr')

    证明函数 [repeat_incr] 的通用规约，同时涵盖 [m < 0] 的情形。 *)

Lemma triple_repeat_incr' : forall (p:loc) (n m:int),
  triple (repeat_incr p m)
    (p ~~> n)
    (fun _ => p ~~> (n + max 0 m)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 涉及两个引用的递归函数 *)

(** 考虑函数 [step_transfer p q]，只要 [q] 的内容为正，它就反复将引用 [p] 加一并将引用
    [q] 减一。

OCaml:

    let rec step_transfer p q =
      if !q > 0 then (
        incr p;
        decr q;
        step_transfer p q
      )
*)

Definition step_transfer :=
  <{ fix 'f 'p 'q =>
       let 'm = !'q in
       let 'b = 'm > 0 in
       if 'b then
         incr 'p;
         decr 'q;
         'f 'p 'q
       end }>.

(** [step_transfer] 的规约与先前介绍的函数 [transfer] 基本相同，唯一区别在于此处我们
    假定 [q] 的内容非负。 *)

Lemma triple_step_transfer : forall p q n m,
  m >= 0 ->
  triple (step_transfer p q)
    (p ~~> n \* q ~~> m)
    (fun _ => p ~~> (n + m) \* q ~~> 0).

(** **** 练习： 2 stars，标准，特别有用 (triple_step_transfer)

    验证函数 [step_transfer]。提示：仿照 [triple_repeat_incr'] 的模式建立归纳。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 使用状态计算阶乘 *)

(** 作为本章的收尾，考虑一个使用可变状态计算阶乘的函数。 *)

(** 标准的 OCaml 实现如下：

OCaml:

    let factoimp n =
      let r = ref 1 in
      for i = 1 to n do
        r := !r * (i+1);
      done;
      !r

    与其在此阶段讲解如何处理 for 循环，我们改用辅助递归函数来编码该循环。 *)

(** 辅助函数 [factoimp_aux r i n] 从循环索引 [i] 开始执行上述 for 循环的操作，直至达到
    [n]。主函数 [factoimp n] 在名为 [r] 的新引用单元中计算 [n] 的阶乘，然后返回 [r]
    的内容。

OCaml:

    let rec factoimp_aux r i n =
      if i < n then (
        r := !r * (i+1);
        factoimp_aux r (i+1) n
      )

    let factoimp n =
      let r = ref 1 in
      factoimp_aux r 1 n;
      !r
*)

Definition factoimp_aux : val :=
  <{ fix 'f 'r 'i 'n =>
       let 'b = 'i < 'n in
       if 'b then
         let 'j = 'i + 1 in
         let 's = !'r in
         let 'p = 's * 'j in
         'r := 'p;
         'f 'r 'j 'n
       end }>.

Definition factoimp : val :=
  <{ fun 'n =>
       let 'r = ref 1 in
       factoimp_aux 'r 1 'n;
       let 'm = !'r in
       free 'r;
       'm }>.

(** **** 练习： 3 stars，标准，特别有用 (triple_factoimp_aux)

    验证函数 [triple_factoimp_aux]。提示：归纳的建立已给出。在证明中使用 [facto_succ]。 *)

Lemma triple_factoimp_aux : forall (r:loc) (i n:int),
  0 <= i <= n ->
  triple (factoimp_aux r i n)
    (r ~~> facto i)
    (fun _ => r ~~> facto n).
Proof using.
  introv. induction_wf IH: (upto n) i. introv Hn.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，特别有用 (triple_factoimp)

    现在验证函数 [factoimp]。提示：使用 [xapp triple_factoimp_aux] 对辅助函数
    [factoimp_aux] 的调用进行推理，并使用 [facto_init]。为简化起见，我们假定 [n >= 1]
    而非 [n >= 0]。在后文的可选内容一节中，我们将说明如何推广证明以处理 [n = 0] 的情形。 *)

Lemma triple_factoimp : forall n,
  n >= 1 ->
  triple (factoimp n)
    \[]
    (fun r => \[r = facto n]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 小结 *)

(** 本章介绍了以下概念：

    - 「堆谓词」，用于在分离逻辑中描述内存状态。
    - 【规约三元组|Specification Triple】，形如 [triple t H Q]，将项 [t]、前置条件
      [H] 与后置条件 [Q] 关联起来。
    - 【验证三元组|Verification Triple】，形如 [PRE H CODE F POST Q]，是由框架生成的
      特定形式的三元组。
    - 「蕴含式」，形如 [H ==> H'] 或 [Q ===> Q']，断言某个前置或后置条件弱于另一个。
    - 自定义证明策略，称为「x-策略」，是专门用于消除这些证明义务的策略。

    本导论章介绍了若干用于描述内存状态的具体堆谓词，包括：

    - [p ~~> n]，描述位置 [p] 处内容为 [n] 的内存单元，
    - [\[]]，描述空状态，
    - [\[P]]，同样描述空状态，并额外断言命题 [P] 为真，
    - [H1 \* H2]，描述由两个不相交部分组成的状态，一部分满足 [H1]，另一部分满足 [H2]，
    - [\exists x, H]，用于在后置条件中量化变量。

    所有这些堆谓词的类型均为 [hprop]，即关于内存状态的谓词。内存状态的类型为 [heap]，
    因此 [hprop] 定义为 [heap->Prop]。

    实际程序的验证通过 x-策略完成，其名称均以字母「x」开头。这些策略包括：

    - [xwp] 用于启动证明，
    - [xapp] 用于对函数应用进行推理，
    - [xval] 用于对返回值进行推理，
    - [xif] 用于对条件语句进行推理，
    - [xsimpl] 用于化简或证明蕴含式（[H ==> H'] 与 [Q ===> Q']）。

    除 x-策略外，证明脚本还利用了标准 Rocq 策略以及 TLC 库提供的策略，TLC 提供了许多
    实用的通用策略。本章中我们用到了以下几个 TLC 策略：

    - [math]，[lia] 的变体，用于证明数学目标，
    - [induction_wf]，用于建立良基归纳证明，
    - [gen]，用于为归纳泛化变量。 *)

(* ################################################################# *)
(** * 可选内容 *)

(** 函数 [factoimp n] 不仅在 [n >= 1] 时正确计算 [n] 的阶乘，在 [n = 0] 时同样正确。
    然而，论证这一事实并不完全直截了当。一种朴素的做法是单独构造一个证明，说明
    [factoimp 0] 返回 [1]。这种单独的证明如下所示。 *)

Lemma triple_factoimp_aux_zero : forall (r:loc) (i n:int),
  i = 1 ->
  n = 0 ->
  triple (factoimp_aux r i n)
    (r ~~> facto i)
    (fun _ => r ~~> facto n).
Proof using.
  introv. introv Hi Hn.
  xwp. xapp. xif; intros C.
(** 情况 [i >= n] 不可能发生 *)
  { false. math. }
(** 情况 [i < n] 成立，因为 [facto 0 = facto 1] *)
  { xval. xsimpl. subst.
    rewrite facto_init; [|math].
    rewrite facto_init; [|math]. auto. }
Qed.

Lemma triple_factoimp_zero : forall n,
  n = 0 ->
  triple (factoimp n)
    \[]
    (fun r => \[r = facto n]).
Proof using.
  introv Hn. xwp. xapp. intros r.
(** 此处调用特化于 [n = 0] 情形的 [factoimp_aux] 规约。 *)
  xapp triple_factoimp_aux_zero. { math. } { math. }
  { rewrite* facto_init. { math. } }
  xapp. xapp. xval. xsimpl. auto.
Qed.

(** 我们刚才的做法是将整段代码验证了两遍：一遍验证 [n >= 1] 时的正确性，另一遍验证
    [n = 0] 的情形。对同一段代码重复验证两遍通常不是好做法，因为所得脚本包含大量重复。
    幸运的是，在大多数情况下可以单遍完成代码验证。在本例中，只需将前置条件取为两种可能
    情况的析取：[i = 1 /\ n = 0] 或 [0 <= i <= n]。 *)

(** **** 练习： 4 stars，标准，特别有用 (triple_factoimp_aux')

    改进 [triple_factoimp_aux] 的证明，采用更宽松的前置条件以同时涵盖 [n = 0] 的情形。
    提示：使用 [destruct Hn as [(?&?)|?]] 执行分类讨论。 *)

Lemma triple_factoimp_aux' : forall (r:loc) (i n:int),
  (i = 1 /\ n = 0) \/ (0 <= i <= n) ->
  triple (factoimp_aux r i n)
    (r ~~> facto i)
    (fun _ => r ~~> facto n).
Proof using.
  introv. induction_wf IH: (upto n) i. introv Hn.
  (* 在这里填写 *) Admitted.

(** **** 练习： 4 stars，标准，特别有用 (triple_factoimp')

    改进 [triple_factoimp] 的证明，采用更宽松的前置条件以同时涵盖 [n = 0] 的情形。
    提示：使用策略 [destruct (classic (n = 0))] 对 [n] 是否为零进行分类讨论；但请务必
    在证明中尽可能晚地执行分类讨论，以避免重复。 *)

Lemma triple_factoimp' : forall n,
  n >= 0 ->
  triple (factoimp n)
    \[]
    (fun r => \[r = facto n]).
Proof using. (* 在这里填写 *) Admitted.

(* ################################################################# *)
(** * 历史注记 *)

(** 分离逻辑的核心思想由 John Reynolds 提出，部分受 [Burstall 1972] (in Bib.v) 早期工作的
    启发。Reynolds 在 1999 年秋季的讲座中阐述了这些想法。最初提出的规则后来被发现并不可靠，
    但 [Ishtiaq and O'Hearn 2001] (in Bib.v) 注意到它与 [O'Hearn and Pym 1999] (in Bib.v) 提出的
    【束蕴含逻辑|Logic of Bunched Implications】之间存在紧密联系，从而引出了构建可靠
    程序逻辑的思路。此后不久，关于分离逻辑的奠基性论文发表在 CSL 研讨会
    [O'Hearn, Reynolds, and Yang 2001] (in Bib.v) 与 LICS 会议 [Reynolds 2002] (in Bib.v) 上。

    本文件所展示的分离逻辑规约及使用 x-策略的证明脚本直接改编自 CFML 工具（2010–2023），
    该工具主要由 Arthur Charguéraud 开发。分离逻辑谓词的记法则直接受 Ynot 项目
    [Chlipala et al 2009] (in Bib.v) 所引入记法的启发。参考文献见 [Bib] 章。 *)

(* 2026-12-11 18:05 *)
