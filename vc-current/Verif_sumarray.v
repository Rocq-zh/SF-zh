(** * Verif_sumarray: 可验证 C 导论 *)

(* ================================================================= *)
(** ** 已验证软件工具链 *)

(** 【已验证软件工具链|Verified Software Toolchain】是一套用于证明
  C 程序【功能正确性|Functional Correctness】的工具集，它包括：
  - 一种名为【可验证 C|Verifiable C】的【程序逻辑|Program Logic】，
    它基于【分离逻辑|Separation Logic】。
  - 一个名为 VST-Floyd 的【证明自动化|Proof Automation】系统，
    协助你把该程序逻辑应用到你的程序上。
  - 一个 Rocq 中的【可靠性|Soundness】证明。它保证：你为程序证明的
    任何性质，确实都在 C 源语言【操作语义|Operational Semantics】
    的任何执行中成立。而且，该证明与 CompCert 经验证的优化 C 编译器的
    正确性证明【可复合】。于是，你还能获得关于汇编语言程序行为的保证。

  【《软件基础》】这一卷教你如何使用可验证 C 与 VST-Floyd
  来证明 C 程序正确。在此过程中，你将学到一些关于
  【霍尔逻辑|Hoare Logic】与分离逻辑的关键概念。
  本书【不】涵盖 VST 的可靠性证明（该证明在
  _Program Logics for Certified Compilers_ 一书中有所描述
  [Appel 2014] (in Bib.v)）。 *)

(* ================================================================= *)
(** ** 如何使用本教材 *)

(** 前两章（本章与 [Verif_reverse]）逐个特性地介绍可验证 C，
  以两个示例 C 程序演示：对一个数组求和，以及反转一个【链表|Linked List】。
  最好在 Rocq 中单步执行这两章来理解它们。这样你可以在每个阶段
  看到证明目标；仅在 HTML 中阅读它们收益较小。
  这两章紧密跟随【Verifiable C 参考手册】[VC.pdf]的前 48 个小章。
  该手册随 VST 一起分发。你可以在随【《软件基础》】这一卷
  分发的副本中找到它。前两章没有习题。

  【《软件基础》】的这一【可验证 C】卷是自足的，
  你无需到参考手册 [VC.pdf] 中查资料。
  但若要使用本教材所需之外的可验证 C 特性，
  [VC.pdf] 会非常有用。SEE ALSO（另见）一词提示了
  参考手册的哪些章节涵盖了本文讨论的特性。

  其余 7 章【主要】是习题。最好的学习方法是亲自动手。
  因此每一章都给出一个小 C 程序，并引导你自己去验证它。
  「压轴习题」是验证一个带【外链|External Chaining】的哈希表。 *)

(* ================================================================= *)
(** ** 一个对数组求和的 C 程序 *)

(** 这里有一个小 C 程序 [sumarray.c]：

    #include <stddef.h>

    unsigned sumarray(unsigned a[], int n) {
      int i; unsigned s;
      i=0;
      s=0;
      while (i<n) {
        s+=a[i];
        i++;
      }
      return s;
    }

    unsigned four[4] = {1,2,3,4};

    int main(void) {
      unsigned int s;
      s = sumarray(four,4);
      return (int)s;
    }
*)

(* ================================================================= *)
(** ** 工作流 *)

(** 另见：VC.pdf 第 3 章（_Workflow_）、
     第 4 章（_Verifiable C_）、第 5 章（_clightgen_）、第 6 章（_ASTs_） *)

(** 要验证一个 C 程序，如 [sumarray.c]，使用 CompCert 前端
  把它解析成【抽象语法树|Abstract Syntax Tree】（AST）。
  对于【《软件基础》】这一卷的所有章节，我们已经为你做好了这件事，
  所以你不必安装 clightgen。一般而言，你要做的是：

   clightgen -normalize sumarray.c

  构建 CompCert 时，运行 ./configure 并提到 -clightgen 选项。
  这样，[clightgen] 就会作为 CompCert 工具的一部分被安装。

  [clightgen] 的输出是一个文件 [sumarray.v]。它包含一个
  Rocq【归纳|Inductive】数据结构，描述源程序的语法树。
  你可以在当前目录中打开 [sumarray.v] 并检视它。 *)

(* ================================================================= *)
(** ** 开始验证吧！ *)

(** 另见：VC.pdf 第 8 章（_Functional model, API spec_） *)

(** 本文件 [Verif_sumarray.v] 包含程序 [sumarray.c]
    功能正确性的一份【规约|Specification】，
    随后是该程序满足其规约的证明。

    对于更大的程序，人们通常会把它拆成三个或更多文件：
    - 功能模型（通常写成一个 Rocq 函数）
    - API 规约
    - 函数体正确性证明，每个函数一个。 *)

(* ----------------------------------------------------------------- *)
(** *** 确保安装了正确版本的 VST *)

Require VC.Preface.  (* 检查 VST 的版本是否正确 *)

(* ----------------------------------------------------------------- *)
(** *** 标准样板 *)

(** 每份 API 规约都以同样的【样板|Boilerplate】开头；
    唯一不同的是程序的名字，在本例中是 [sumarray]。 *)

Require Import VST.floyd.proofauto.
Require Import VC.sumarray.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.

(** 第一行导入可验证 C 及其 _Floyd_ 证明自动化库。
    第二行导入待验证程序的 AST。
    第三行处理 AST 中所有的结构体与联合定义，
    第四行处理【全局变量|Global Variable】声明。 *)

(* ----------------------------------------------------------------- *)
(** *** 功能模型 *)

(** 为证明 [sumarray.c] 的正确性，我们首先写出
   对一个序列求和的【功能模型】。
   我们可以用列表折叠来表达一个整数列表中所有元素之和： *)

Definition sum_Z : list Z -> Z := fold_right Z.add 0.

(** 然后我们证明功能模型的性质：在本例中，
    是 [sum_Z] 与列表连接如何相互作用。 *)

Lemma sum_Z_app:
  forall a b, sum_Z (a++b) =  sum_Z a + sum_Z b.
Proof.
  intros. induction a; simpl; lia.
Qed.

(** 功能模型中使用的数据类型可以是任何种类的数学。
  只要我们能把它们与 C 程序使用的整数、元组和序列联系起来即可。
  但数学整数 [Z] 与 32 位模整数 [Int.int] 往往是相关的。
  注意，这份功能规约不依赖 [sumarray.v]，
  也不依赖可验证 C 库中的任何东西。这是典型且可取的：
  功能模型关乎数学，而非 C 编程。 *)

(* ================================================================= *)
(** ** sumarray.c 程序的 API 规约 *)

(** C 程序的【应用程序接口|Application Programmer Interface】（API）
   在其头文件中表达：函数原型与数据结构定义。
   它们解释如何调用各模块的功能。在可验证 C 中，
   一份【API 规约】写成一系列【函数规约】
   （[funspec]），与函数原型相对应。 *)

Definition sumarray_spec : ident * funspec :=
DECLARE _sumarray
 WITH a: val, sh : share, contents : list Z, size: Z
 PRE [ tptr tuint, tint ]
  PROP  (readable_share sh; 0 <= size <= Int.max_signed;
         Forall (fun x => 0 <= x <= Int.max_unsigned) contents)
  PARAMS (a; Vint (Int.repr size))
  SEP   (data_at sh (tarray tuint size) (map Vint (map Int.repr contents)) a)
 POST [ tuint ]
  PROP () RETURN (Vint (Int.repr (sum_Z contents)))
  SEP (data_at sh (tarray tuint size) (map Vint (map Int.repr contents)) a).

(** 这条 [DECLARE] 语句的类型是 [ident*funspec]。
  它把一个函数的名字（标识符 [_sumarray]）与一份函数规约关联起来。
  标识符 [_sumarray] 直接来自 [clightgen] 所解析的 C 程序。
  如果你好奇，可以在 [sumarray.v]（[clightgen] 的输出）中
  查找 [Definition _sumarray := ...]。在 [sumarray.v] 稍后的地方，
  你可以看到 [Definition f_sumarray]，那是 C 语言的函数体
  （表示成语法树）。

  一个函数由它的【前置条件|Precondition】与【后置条件|Postcondition】
  来规约。
  [WITH] 子句对可能同时出现在前置条件与后置条件中的
  Rocq 值进行量化。前置条件可以访问函数参数
  （本例中是 [a] 与 [size]），后置条件可以访问
  返回值 [(sum_Z contents)]。

  函数的前置条件、后置条件与【循环不变式|Loop Invariant】，
  都是关于特定程序点处变量与内存状态的【断言|Assertion】。
  在断言 [PROP(P) LOCAL(Q) SEP(R)] 中，序列 [P] 中的
  命题都是 Rocq 类型 [Prop]。它们描述独立于程序状态而为真的东西。
  在上面的前置条件中，语句 [0 <= size <= Int.max_signed]
  【恰好在变量 [size] 的量化范围之内】为真；
  该变量由 [WITH] 绑定，并贯穿 [PRE] 与 [POST] 断言。

  描述 C【局部变量|Local Variable】内容的 [LOCAL] 子句，
  随上下文不同而有不同形式：
  - 在函数前置条件中，我们写 PROP/PARAMS/SEP，即
    [PARAMS] 按顺序列出 C 函数参数的值。
  - 在函数后置条件中，我们写 [RETURN(v)] 来指明
    函数的返回值。
  - 在函数体内部（在断言与不变式中）我们写 [LOCAL]
    来描述局部变量（包括参数）的值。

  无论是 PARAMS、RETURN 还是 LOCAL，我们谈的都是
  参数或局部变量中所包含的【值】。
  一般而言，C 标量变量保存某种 [val] 类型的东西；
  该类型由 CompCert 定义为： *)
Print val.
(*
 Inductive val: Type :=
| Vundef: val
| Vint: int -> val
| Vlong: int64 -> val
| Vfloat: float -> val
| Vsingle: float32 -> val
| Vptr: block -> ptrofs -> val. *)

(** 在断言 [PROP(P) LOCAL(Q) SEP(R)] 中，[SEP] 的合取项 [R]
  是分离逻辑中的【空间断言|Spatial Assertion】。
  在我们的示例前置条件中，只有一个 SEP 合取项，即一个 [data_at] 断言。
  它说：在内存地址 [a] 处，有一个类型为

  array[size] of unsigned int;

  的数据结构，带访问权限 [sh]。该数组的内容是序列
  [map Vint (map Int.repr contents)]。

  后置条件由 [POST [ tuint ]] 引入，表明
  该函数返回一个 [unsigned int] 类型的值。这份后置条件中
  没有 [PROP] 语句。现在没有任何永真的事实成立，
  除非它在进入函数时就已经为真。

  [RETURN(v)] 给出返回值 [v]；void 函数用 [RETURN()]。

  后置条件的 [SEP] 子句提到前置条件中的所有空间资源，
  减去已被释放（去分配）的，加上已被 malloc 分配的。

  因此，[sumarray] 的规约是这样：
  「在对 sumarray 的任何调用处，都存在值
  [a, sh, contents, size]，使得 [sh] 至少给出读权限；
  [size] 可表示为一个非负的 32 位有符号整数；
  函数参数 [_a] 包含值 [a]，[_n] 包含 [size] 的 32 位表示；
  且内存中地址 [a] 处有一个带权限 [sh] 的数组，
  其内容为 [contents]。函数返回一个等于
  [sum_int(contents)] 的值，并且不改动内存中的数组。」  *)

(* ----------------------------------------------------------------- *)
(** *** main() 的函数规约 *)

(** [main] 的函数规约有一种特殊形式，我们在下文
   名为【全局变量与 main】的章节中讨论。
   特别地，它的前置条件用 [main_pre] 定义。 *)
Definition main_spec :=
 DECLARE _main
  WITH gv : globals
  PRE  [] main_pre prog tt gv
  POST [ tint ]
     PROP()
     RETURN (Vint (Int.repr (1+2+3+4)))
     SEP(TT).
(** 这份后置条件说明我们确实对全局数组
   [four] 求了和。 *)

(* ----------------------------------------------------------------- *)
(** *** 整数溢出

    在可验证 C 的有符号整数算术中，你必须证明不会发生
  【溢出|Overflow】（如果系统不能自动证明的话）。对无符号整数，
  算术按模 2^n 处理（n 通常是 32 或 64），溢出不成问题。
  函数 [Int.repr: Z -> int] 通过取（符号扩展的）低 32 位，
  把数学整数截断为 32 位整数。
  [Int.signed: int -> Z] 则把它们注回有符号整数。

  [sumarray] 程序对 [s] 与数组内容使用无符号算术；
  对 [i] 使用有符号算术。

  后置条件保证返回的值是
  [Int.repr (sum_Z contents)]。但如果所有 [s] 的和
  大于 2^32，以至于该和放不进 32 位有符号整数呢？
  那么 [Int.unsigned(Int.repr (sum_Z contents)) <> sum_Z contents]。
  一般而言，要让关于 [Int.repr(x)] 的断言【有用】，
  还需要知道 [0 <= x <= Int.max_unsigned] 或
  [Int.min_signed <= x <= Int.max_signed]。
  [sumarray] 的调用者多半需要证明
  [0 <= sum_Z contents <= Int.max_unsigned]，
  才能充分利用该后置条件。 *)

(* ================================================================= *)
(** ** 打包 Gprog 与 Vprog *)

(** 另见：VC.pdf 第 9 章（_Proof of the sumarray program_） *)

(** 为证明整个程序的正确性，
  - 1. 把各函数的 API 规约收集到 [Gprog] 中。
  - 2. 用一个 [semax_body] 证明，证明每个函数满足
    它自己的 API 规约。
  - 3. 用一个 [semax_func] 证明把一切联结起来。

第一步很容易： *)

(* 把所有 API 规约打包在一起。 *)
Definition Gprog := [sumarray_spec; main_spec].

(** [Gprog] 中装的是我们用 [DECLARE] 构造的 funspec。
  （在多模块程序中，我们还会包含导入的 funspec。）

 除了 [Gprog] 之外，API 规约还包含 [Vprog]，
 即全局变量类型规约的列表。它由上面「样板」代码中的
 [mk_varspecs] 策略自动计算得出。 *)

Print Vprog.
(*   = [(_four, tarray tuint 4)]  : varspecs *)
Print varspecs.
(*   = list (ident * type) *)

(** 对每个 C 语言全局变量，[Vprog] 给出它的
  名字与它的 C 语言类型。 *)

(* ================================================================= *)
(** ** sumarray 程序的证明 *)

(** 现在来证明 [f_sumarray]，即 [sumarray()] 函数的函数体，
   在全局语境 [(Vprog,Gprog)] 下满足 [sumarray_spec]。 *)
Lemma body_sumarray: semax_body Vprog Gprog f_sumarray sumarray_spec.

(** 这里 [f_sumarray] 是 [clightgen] 解析出的实际函数体
  （C 代码的 AST）；你可以在 [sumarray.v] 中读到它。
  你可以把 [body_sumarray] 读作声称：在 [Vprog] 与
  [Gprog] 的语境下，函数体 [f_sumarray] 满足它的规约
  [sumarray_spec]。我们需要这个语境。它用于防止 sumarray 函数
  引用全局变量（[Vprog] 提供该变量的类型），
  或调用全局函数（[Gprog] 提供该函数的 API 规约）。 *)

(** 现在，[body_sumarray] 的证明。 *)

Proof.

(** 如果你把这当作静态文档来读，那么应该考虑
 切换到你最喜欢的 Rocq 开发环境。在那里，你可以
 逐个策略地单步执行本章余下的内容，并检视
 每个点上的证明状态。 *)

(* ----------------------------------------------------------------- *)
(** *** start_function *)

(** 另见：VC.pdf 第 10 章（_start_function_）

 谓词 [semax_body] 陈述了函数体的霍尔三元组，
 [Delta |- {Pre} c {Post}]。其中 [Pre] 与 [Post] 取自
 [funspec]，[c] 是函数的函数体。类型语境 [Delta]
 由全局类型语境叠加该函数的参数类型与局部类型计算得出。

 为此，我们从策略 [start_function] 开始。它处理一些
 简单的簿记工作，并把待证的霍尔三元组表达出来。 *)

start_function. (* 在 semax_body 证明的开头总是这样做 *)

(** 你现在看到线上方的一些假设是：
  - [a, sh, contents, size]，直接取自 [sumarray_spec]
       的 WITH 子句；
  - [Delta_specs]，即 Floyd 的证明策略将在其中查找
       全局函数规约的语境；
  - [Delta]，即 Floyd 将在其中查找局部与全局变量
       类型的语境；
  - [SH,H,H0]，恰好取自 [sumarray_spec] 前置条件的
       [PROP] 子句。
  线上方还有两个【缩写】，
  [POSTCONDITION] 与 [MORE_COMMANDS]，下文讨论。 *)

(* ----------------------------------------------------------------- *)
(** *** 前向符号执行 *)

(** 另见：VC.pdf 第 11 章（_forward_）。

  我们用【前向符号执行|Forward Symbolic Execution】做霍尔逻辑证明。
  在这个函数体的开头，我们的证明目标是关于语句
  [(i=0; ...more commands...)] 的一个【霍尔三元组|Hoare Triple】。
  在 [{P}(i=0;...more...){R}] 的前向霍尔逻辑证明中，
  我们可能先应用串行规则：

    {P}(i=0;){Q}  {Q}(...more...){R}
    ---------------------------------
    {P}(i=0;...more...){R}

  假定我们能导出某个适当的断言 [Q]。
  对许多种类的语句（【赋值|Assignment】、return、break、continue），
  [Q] 由 [forward] 策略自动导出。它应用的是
  最强后置条件风格的证明规则。
  现在让我们应用 [forward] 策略： *)

forward.  (* i = 0; *)

(** 看当前证明目标的前置条件，即 [semax] 的第二个参数；
  它形如 [PROP(...) LOCAL(...) SEP(...)]。
  该前置条件也是 [i=0;] 的【后置条件】。
  它很像 [i=0;] 的【前置条件】，只有一处不同：
  我们现在知道 [i] 等于 [0]。这在 [LOCAL] 部分
  表达为 [temp _i (Vint (Int.repr 0))]。 *)

Check 0.  (* : Z，即数学整数零。 *)
Check (Int.repr 0).  (* : int，即表示 0 的 32 位整数。 *)
Check (Vint (Int.repr 0)).  (* : val，即 CompCert 值的类型 *)
Check (temp _i (Vint (Int.repr 0))).  (* : localdef，即 LOCAL 断言的类型 *)

(* ----------------------------------------------------------------- *)
(** *** abbreviate、MORE_COMMANDS、POSTCONDITION

     在对一个大函数做前向符号执行（前向 Floyd/霍尔证明）时，
  你通常不希望在证明【子目标|Subgoal】中看到整个函数体。
  因此系统用 Rocq【隐式参数|Implicit Arguments】的魔力
  为你缩写一些东西。 *)

Check @abbreviate.
(*   : forall A : Type, A -> A *)
About abbreviate.
(*   Arguments A, x are implicit and maximally inserted  . . . *)

(** 我们在这里看到，[abbreviate] 只是【恒等函数|Identity Function】，
   它的【两个】参数都是隐式的！ *)

(** 要检视 MORE_COMMANDS 的实际内容，只需这样做： *)

unfold abbreviate in MORE_COMMANDS.

(** 或者换个办法， *)
subst MORE_COMMANDS; unfold abbreviate.

(** 类似地，要看 POSTCONDITION，只需做， *)

unfold abbreviate in POSTCONDITION.

(* ----------------------------------------------------------------- *)
(** *** 提示

    在任何 VST 证明状态中，[hint] 策略都会打印一条建议
  （如果它能给出的话），帮助你在证明中取得进展。
  在单步执行本章的案例时，
  在任何地方插入 [hint] 看看它说什么。 *)

hint.
(** 然后删掉这些【提示|Hint】！（它们会拖慢你证明的重放。） *)

(** 这里的提示建议使用 [abbreviate_semax]，它会撤销
  我们上面做过的 [unfold abbreviate]。其实这是可选的；
  如果我们不做 [abbreviate_semax]，下一个 [forward] 策略
  会替我们做。 *)

abbreviate_semax.
hint.
(** 这一次，提示建议我们试试 'forward'。 *)

(* ----------------------------------------------------------------- *)
(** *** 前向执行过另一条赋值语句。 *)
forward.  (* s = 0; *)

(** [forward] 策略作用于赋值语句、break、
   continue 与 return。 *)

(* ----------------------------------------------------------------- *)
(** *** while 循环，forward_while *)

(** 另见：VC.pdf 第 13 章（_if, while, for_）与第 14 章（_while loops_）。

   要对 [while] 循环做符号执行，使用
   [forward_while] 策略；你必须提供一个循环不变式。 *)
forward_while
 (EX i: Z,
   PROP  (0 <= i <= size)
   LOCAL (temp _a a;
          temp _i (Vint (Int.repr i));
          temp _n (Vint (Int.repr size));
          temp _s (Vint (Int.repr (sum_Z (sublist 0 i contents)))))
   SEP   (data_at sh (tarray tuint size) (map Vint (map Int.repr contents)) a)).

(** 循环不变式是一个断言，几乎总是写成
  存在量词的形式 [EX...PROP(...)LOCAL(...)SEP(...)]。
  循环的每次迭代都有一个状态，由某个（些）迭代变量的
  不同取值刻画。[EX] 绑定那个值。

  [forward_while] 留下四个子目标；这里我们用 - 项目符号
  给它们标号。 *)
- hint.
(** 第一个子目标是证明当前断言（前置条件）
  蕴含该循环不变式。 *)

(* ----------------------------------------------------------------- *)
(** *** 证明分离逻辑的蕴含式 *)

(** 另见：VC.pdf 第 15 章（_PROP LOCAL SEP_）与第
     16 章（_Entailments_）

  这个证明目标是一个【蕴含式|Entailment】，[ENTAIL Delta, P |-- Q]，
  意思是「在语境 [Delta] 下，任何满足 [P] 的状态也满足 [Q]。」

  在本例中，该蕴含式的右侧是存在量化的。它说：
  存在一个值 [i]，使得（除其他外）
  [temp _i (Vint (Int.repr i))]，即 C 变量 [_i]
  包含值 [i]。但该蕴含式的左侧说
  [temp _i (Vint (Int.repr 0))]，即 C 变量 [_i] 包含 0。

  这类似于下面的情形： *)

Set Nested Proofs Allowed.
Goal forall (f: Z->Z) (x: Z), f(x)=0 -> exists i:Z, f(x)=i.
  intros.

(** 为证明这样的目标，人们使用 Rocq 的 [exists] 策略
  来展示 [i] 的一个值： *)
  exists 0.
  auto.
Qed.

(** 在分离逻辑的蕴含式中，人们可以用 [Exists] 策略
  为右侧的 [EX] 展示被量化变量的一个值来证明它： *)
  Exists 0.   (* 实例化 |-- 右侧的存在量词   *)

(** 注意 [i] 现在在右侧已被替换为 [0]。

   为证明蕴含式，我们通常使用 [entailer!] 策略
   尽可能地简化它。在许多情况下，它还能直接
   把蕴含式证明出来。 *)

  entailer!.

(** 在本例中，它完全解决了；在其他情形中，entailer!
    会为你留下子目标去证明。 *)

(* ----------------------------------------------------------------- *)
(** *** 对循环测试做类型检查 *)
- hint.
(** [forward_while] 的第二个子目标总是证明
  循环测试表达式能求值而不崩溃。也就是说，
  它引用的所有变量都存在且已初始化；
  它不除以零，等等。

  我们称这是一个「类型检查条件」，即谓词 [tc_expr]。
  在本例中，必须执行的是 while 循环测试 [i<n]，
  所以我们在蕴含式的右侧看到
  [tc_expr Delta (! (_i < _n))]。

  这些 [tc_expr] 目标常常被 [entailer!] 自动解决。 *)
  entailer!.

  (** 确实，这个子目标被解决了。 *)

(* ----------------------------------------------------------------- *)
(** *** 证明循环体保持循环不变式 *)
- hint.
(** [forward_while] 的第三个子目标是证明
    循环体保持循环不变式。
   我们必须前向符号执行穿过循环体。 *)

(** 另见：VC.pdf 第 17 章（_Array subscripts_） *)

(** 检视循环体开头的证明目标。线上方是变量 [i]，
    由 [forward_while] 从循环不变式中的存在量词 [EX i:Z]
    自动引入。

    循环体中的第一条 C 命令是数组下标
    [ _x = a[_i]; ]。为了证明这条语句，[forward]
    策略需要能够证明 [i] 在数组界内。
    当我们尝试 [forward] 时，它失败了： *)

Fail forward. (* x = a[i]

    [forward] 失败，并告诉我们先让 [0 <= i < Zlength contents]
   变为可证明的。这条辅助事实将帮助它证明数组下标 [i]
   在数组 [a] 的界内。它要求我们断言并证明某个
   足以蕴含这一点的事实。

   线上方有 [0<=i] 与 [i<size]。因此，如果我们能证明
   [Zlength contents = size]，那就足够了。遗憾的是，
   做 [assert (Zlength contents = size)] 行不通，
   因为线上方没有足够的信息来证明它。 *)

(** 另见：VST.pdf 的 [assert_PROP] 一章

   证明 [Zlength contents = size] 所需的信息来自
   当前 [semax] 目标的【前置条件】。在前置条件中，我们有

   data_at sh (tarray tuint size) (map Vint (map Int.repr contents)) a

   [data_at] 谓词总是强制一个数组的「内容」列表
   恰好与数组的长度相同。

   要在断言中利用前置条件的事实，请使用 [assert_PROP]。 *)

assert_PROP (Zlength contents = size). {

(** 证明目标是一个蕴含式，当前前置条件在左，
    待证的命题在右。与往常一样，为证明蕴含式，
    我们使用 [entailer!] 策略来简化证明目标： *)

  entailer!.
(** 确实，[entailer!] 几乎做完了全部工作。如果你想了解
   [entailer!] 的细节，撤销最后一步并使用这两个策略：
   [go_lower.  saturate_local.]
   [go_lower] 处理蕴含式的 PROP 与 LOCAL 部分。
   [saturate_local] 从左侧的 [mpred] 导出所有可导出的
   命题事实，并把它们放在线上方。在本例中，线上方是
   [Zlength (unfold_reptype (map Vint (map Int.repr contents))) = size]。
   这正是我们需要的事实。 *)
  hint.
(** [hint] 建议 [list_solve] 能解决这个目标
   [Zlength contents = Zlength (map Vint (map Int.repr contents))]。
   确实，[list_solve] 知道许多关于列表算子
   [Zlength, map, sublist,] 等相互作用的知识。

   或者，我们可以「手工」解决该目标： *)
  do 2 rewrite Zlength_map. reflexivity.
}
hint.

(** 现在线上方有了 [Zlength contents = size]，我们就可以
   [forward] 执行过该数组下标语句了。 *)
forward. (* [x = a[i];] *)

(** 现在 [forward] 执行过循环体的其余部分。 *)
forward. (* s += x; *)
forward. (* i++; *)

(** 另见：VC.pdf 第 18 章（_At the end of the loop body_） *)

(** 我们已经到达循环体的末尾。
   现在该证明【当前前置条件】蕴含该循环不变式。
   该前置条件就是循环体的后置条件。 *)
 Exists (i+1).
 entailer!.
 f_equal. f_equal.

(** 这里证明目标是，

   sum_Z (sublist 0 (i + 1) contents) =
   sum_Z (sublist 0 i contents) + Znth i contents

   我们将分阶段证明：

   sum_Z (sublist 0 (i + 1) contents) =
   sum_Z (sublist 0 i contents ++ sublist i (i+1) contents) =
   sum_Z (sublist 0 i contents) + sum_Z (sublist i (i+1) contents) =
   sum_Z (sublist 0 i contents) + sum_Z (Znth i contents :: nil) =
   sum_Z (sublist 0 i contents) + Znth i contents
*)
 rewrite (sublist_split 0 i (i+1)) by lia.
 rewrite sum_Z_app. rewrite (sublist_one i) by lia.
 simpl. lia.
(** 循环之后，我们的前置条件是循环不变式与
     循环测试之否定的合取。  *)

(** 另见：VC.pdf 第 19 章（_Returning from a function_） *)

- hint.

(** 你总是可以 [forward] 执行过一条 [return] 语句。
  得到的证明目标是一个蕴含式：当前前置条件
  蕴含函数的后置条件。 *)

forward.  (* return s; *)

(** 这里我们证明函数体的后置条件蕴含
    函数规约所要求的后置条件。 *)
entailer!.
hint.
autorewrite with sublist in *|-.
hint.
autorewrite with sublist.
hint.
reflexivity.
Qed.

(* ================================================================= *)
(** ** 全局变量与 main() *)

(** 另见：VC.pdf 第 20 章（_Global variables and main_） *)
(* 外部全局初始化数组 [_four] 的内容 *)
Definition four_contents := [1; 2; 3; 4].

Lemma body_main:  semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.

(** C 程序可以有 extern 全局变量，它们或带显式初始化器，
  或隐式初始化为零。因为它们存在于内存中，
  需要用一个分离逻辑谓词来描述。这种谓词是一种「资源」，
  通过 funspec 前置条件与后置条件的 SEP 部分，
  从一个函数传递到另一个函数。最初，所有全局变量资源
  都作为前置条件传入 [main] 函数。内置算子 [main_pre]
  通过检查程序的所有全局声明来计算 [main] 的这个前置条件。

  在本程序中，有一个全局变量，

    unsigned four[4] = {1,2,3,4};

  我们可以在当前证明目标的前置条件中看到它的 SEP 断言：

   data_at Ews (tarray tuint 4)
           (map Vint [Int.repr 1; Int.repr 2; Int.repr 3; Int.repr 4])
           (gv _four)
*)

(** 另见：VC.pdf 第 21 章（_Function_calls_）

  我们准备好证明函数调用 [s = sumarray(four,4);] 了。
  我们使用 [forward_call] 策略。对其实参，我们必须提供
  一个值元组，它实例化被调函数 funspec 的 WITH 子句。
  在 [DECLARE _sumarray] 中，[WITH] 子句读作
  [WITH a: val, sh : share, contents : list Z, size: Z]。
  因此 [forward_call] 的实参必须是类型为
  [(val * share * list Z * Z)] 的四元组。  *)
forward_call (*  s = sumarray(four,4); *)
  (gv _four, Ews, four_contents, 4).

(** [forward_call] 的子目标是，我们必须证明 [sumarray]
  函数前置条件的 PROP 部分。 *)

repeat constructor; computable.

(** 现在我们已经过了该函数调用，可以前向执行过
  return 语句了。 *)
forward. (* return s; *)
Qed.

(* ================================================================= *)
(** ** 把所有函数联结起来 *)

(** 另见：VC.pdf 第 22 章（_Tying all the functions together_）

  C 程序可以做输入/输出，影响外部世界的状态。
  该状态由 [Espec]，即「外部规约」，（抽象地）描述。
  sumarray 程序不做任何输入/输出，所以我们可以使用
  平凡的 [Espec]。我们如下把它提供给
  [semax_prog] 证明（下面 [prog_correct] 引理中）： *)

#[export] Existing Instance NullExtension.Espec.
(** 这是一个【类型类实例】。如果你不熟悉类型类，
  不必担心，只把它当作可以忽略的「样板」。 *)

(** 如果一个完整的 C 程序的所有函数都满足它们的 funspec，
  它就被证明是正确的。我们在 [Gprog] 定义中列出了所有
  这些函数（我们依赖其规约的那些）。判断
  [semax_prog prog Vprog Gprog] 说：「在程序 [prog] 中，
  其 [varspecs] 是 [Vprog]、其 funspec 是 [Gprog]。
  [Gprog] 中提到的每个函数都确实满足它的规约。」 *)

Lemma prog_correct: semax_prog prog tt Vprog Gprog.
Proof.
prove_semax_prog.

semax_func_cons body_sumarray.
semax_func_cons body_main.
Qed.

(* ================================================================= *)
(** ** 额外推荐阅读 *)

(** 推荐：阅读 VC.pdf 第 23-49 章（直到_Pointer comparisons_） *)

(* 2026-12-03 20:34 *)
