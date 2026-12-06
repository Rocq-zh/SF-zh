(** * Verif_sumarray: 可验证 C 导论 *)

(* ================================================================= *)
(** ** 已验证软件工具链 *)

(** 【已验证软件工具链|Verified Software Toolchain】是一套用于证明
  C 程序【功能正确性|Functional Correctness】的工具集，它包括：
  - 一种名为【可验证 C|Verifiable C】的【程序逻辑|Program Logic】，
    它基于【分离逻辑|Separation Logic】。
  - 一个名为 VST-Floyd 的【证明自动化|Proof Automation】系统，
    协助你将该程序逻辑应用于自己的程序。
  - 一项在 Rocq 中完成的【可靠性|Soundness】证明，保证你为程序所证的
    任何性质，在 C 源语言【操作语义|Operational Semantics】的任意一次
    执行中都切实成立。此外，该证明与经验证的 CompCert 优化 C 编译器
    正确性证明【可复合】，从而使你也能获得关于汇编程序行为的保证。

  【《软件基础》】本卷教你如何使用可验证 C 与 VST-Floyd
  证明 C 程序的正确性。在此过程中，你将学到
  【霍尔逻辑|Hoare Logic】与分离逻辑的若干关键概念。
  本书【不】涵盖 VST 的可靠性证明（该证明详见
  _Program Logics for Certified Compilers_ 一书
  [Appel 2014] (in Bib.v)）。 *)

(* ================================================================= *)
(** ** 如何使用本教材 *)

(** 前两章（本章与 [Verif_reverse]）逐项介绍可验证 C 的特性，
  并通过两个示例 C 程序加以演示：数组求和与反转【链表|Linked List】。
  学习这两章的最佳方式是在 Rocq 中单步执行，以便在每个阶段
  观察证明目标；仅在 HTML 中静态阅读收益有限。
  这两章紧扣随 VST 分发的【Verifiable C 参考手册】[VC.pdf] 的前 48 个小章，
  你也可以在随【《软件基础》】本卷一同分发的副本中找到该手册。
  前两章不含习题。

  【《软件基础》】的本卷【可验证 C】内容自足，
  无需查阅参考手册 [VC.pdf]。
  但若想使用本教材范围之外的可验证 C 特性，
  [VC.pdf] 将大有裨益。「另见」（原文 SEE ALSO）标出了
  参考手册中涵盖本文所讨论特性的对应章节。

  其余 7 章【主要】是习题。最好的学习方式是亲自动手，
  因此每章都给出一个小 C 程序，引导你自行完成验证。
  「压轴习题」是验证一个采用【链地址法|External Chaining】的哈希表。 *)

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

(** 要验证 C 程序（如 [sumarray.c]），需先用 CompCert 前端
  将其解析为【抽象语法树|Abstract Syntax Tree】（AST）。
  对于【《软件基础》】本卷的所有章节，我们已预先完成这一步，
  因此你不必安装 clightgen。但通常情况下，你需要运行：

   clightgen -normalize sumarray.c

  在构建 CompCert 时，运行 ./configure 并指定 -clightgen 选项，
  [clightgen] 就会作为 CompCert 工具集的一部分被安装。

  [clightgen] 的输出文件为 [sumarray.v]，其中包含描述源程序语法树的
  Rocq【归纳|Inductive】数据结构。
  你可以在当前目录中打开 [sumarray.v] 查看。 *)

(* ================================================================= *)
(** ** 开始验证吧！ *)

(** 另见：VC.pdf 第 8 章（_Functional model, API spec_） *)

(** 本文件 [Verif_sumarray.v] 给出了程序 [sumarray.c]
    功能正确性的【规约|Specification】，
    随后证明该程序满足这一规约。

    对于更大的程序，通常会将其拆分为三个或更多文件：
    - 功能模型（通常写成一个 Rocq 函数）
    - API 规约
    - 函数体正确性证明，每个文件一个。 *)

(* ----------------------------------------------------------------- *)
(** *** 确保安装了正确版本的 VST *)

Require VC.Preface.  (* 检查 VST 的版本是否正确 *)

(* ----------------------------------------------------------------- *)
(** *** 标准样板 *)

(** 每份 API 规约都以相同的标准【样板|Boilerplate】开头，
    唯一不同的是程序名称（本例中为 [sumarray]）。 *)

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
    即 [sum_Z] 与列表拼接之间的交互关系。 *)

Lemma sum_Z_app:
  forall a b, sum_Z (a++b) =  sum_Z a + sum_Z b.
Proof.
  intros. induction a; simpl; lia.
Qed.

(** 功能模型所用的数据类型可以是任意数学对象，
  只要能将其与 C 程序中的整数、元组和序列关联起来即可。
  不过，数学整数 [Z] 与 32 位模整数 [Int.int] 通常最为相关。
  注意，这份功能规约既不依赖 [sumarray.v]，
  也不依赖可验证 C 库中的任何内容。这很常见，也值得提倡：
  功能模型关注的是数学本身，而非 C 语言编程。 *)

(* ================================================================= *)
(** ** sumarray.c 程序的 API 规约 *)

(** C 程序的【应用程序接口|Application Programmer Interface】（API）
   在头文件中通过函数原型与数据结构定义来表达，
   说明如何调用各模块的功能。在可验证 C 中，
   一份【API 规约】写作一系列与函数原型相对应的【函数规约】
   （[funspec]）。 *)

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

(** 这条 [DECLARE] 语句的类型是 [ident*funspec]，
  它将函数名（标识符 [_sumarray]）与一份函数规约关联起来。
  标识符 [_sumarray] 直接来自 [clightgen] 解析后的 C 程序。
  若你感兴趣，可以在 [sumarray.v]（即 [clightgen] 的输出）中
  查找 [Definition _sumarray := ...]。在 [sumarray.v] 靠后的位置，
  还能看到 [Definition f_sumarray]，即表示为语法树的 C 函数体。

  函数由其【前置条件|Precondition】与【后置条件|Postcondition】共同规约。
  [WITH] 子句量化那些可能同时出现在前置条件与后置条件中的
  Rocq 值。前置条件可访问函数参数
  （本例中为 [a] 与 [size]），后置条件可访问
  返回值 [(sum_Z contents)]。

  函数的前置条件、后置条件与【循环不变式|Loop Invariant】，
  都是关于特定程序点处变量与内存状态的【断言|Assertion】。
  在断言 [PROP(P) LOCAL(Q) SEP(R)] 中，序列 [P] 里的每个命题
  都具有 Rocq 类型 [Prop]，用于描述不依赖程序状态即成立的性质。
  在上述前置条件中，[0 <= size <= Int.max_signed]
  【仅在变量 [size] 的量化作用域内】成立；
  该变量由 [WITH] 绑定，作用域横跨 [PRE] 与 [POST] 两个断言。

  描述 C【局部变量|Local Variable】内容的 [LOCAL] 子句，
  随语境不同而采取不同形式：
  - 在函数前置条件中，写作 PROP/PARAMS/SEP，其中
    [PARAMS] 按顺序列出 C 函数参数的值。
  - 在函数后置条件中，写作 [RETURN(v)] 以指明
    函数的返回值。
  - 在函数体内部（断言与不变式中），写作 [LOCAL]
    以描述局部变量（包括参数）的值。

  无论是 PARAMS、RETURN 还是 LOCAL，讨论的都是
  参数或局部变量中所存的【值】。
  一般而言，C 标量变量保存 [val] 类型的数据，
  CompCert 将该类型定义为： *)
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
  在我们的示例前置条件中，只有一个 SEP 合取项，即一条 [data_at] 断言，
  表示内存地址 [a] 处存有一个类型为

  array[size] of unsigned int;

  的数据结构，具有访问权限 [sh]，且数组内容为序列
  [map Vint (map Int.repr contents)]。

  后置条件由 [POST [ tuint ]] 引入，表明
  该函数返回一个 [unsigned int] 类型的值。这份后置条件中
  没有 [PROP] 语句：此处没有新增任何在进入函数时
  尚未成立的恒真事实。

  [RETURN(v)] 给出返回值 [v]；void 函数用 [RETURN()]。

  后置条件的 [SEP] 子句列出前置条件中的所有空间资源，
  减去已释放的部分，加上经由 malloc 新分配的部分。

  因此，总体而言，[sumarray] 的规约可表述为：
  「在任意一次对 sumarray 的调用处，都存在值
  [a, sh, contents, size]，使得 [sh] 至少具有读权限，
  [size] 可表示为非负 32 位有符号整数，
  函数参数 [_a] 存有值 [a]，[_n] 存有 [size] 的 32 位表示，
  且内存地址 [a] 处存在一个权限为 [sh]、
  内容为 [contents] 的数组。函数返回等于
  [sum_int(contents)] 的值，且不修改内存中的数组。」  *)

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
  【溢出|Overflow】（若系统无法自动证明）。对无符号整数，
  算术按模 2^n 处理（n 通常是 32 或 64），溢出不成问题。
  函数 [Int.repr: Z -> int] 通过取（符号扩展的）低 32 位，
  将数学整数截断为 32 位整数；
  [Int.signed: int -> Z] 则将其还原回有符号整数。

  [sumarray] 程序对 [s] 与数组内容使用无符号算术，
  对 [i] 使用有符号算术。

  后置条件保证返回值为 [Int.repr (sum_Z contents)]。
  但若所有 [s] 的总和超过 2^32，以致无法存入 32 位有符号整数，
  则 [Int.unsigned(Int.repr (sum_Z contents)) <> sum_Z contents]。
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
  - 2. 通过 [semax_body] 证明每个函数均满足自身的 API 规约。
  - 3. 通过 [semax_func] 证明将各部分联结起来。

第一步很容易： *)

(* 把所有 API 规约打包在一起。 *)
Definition Gprog := [sumarray_spec; main_spec].

(** [Gprog] 中存放的是我们用 [DECLARE] 构造的函数规约。
  （在多模块程序中，还会包含导入的函数规约。）

 除了 [Gprog] 之外，API 规约还包含 [Vprog]，
 即全局变量类型规约的列表，由上面「样板」代码中的
 [mk_varspecs] 策略自动计算得出。 *)

Print Vprog.
(*   = [(_four, tarray tuint 4)]  : varspecs *)
Print varspecs.
(*   = list (ident * type) *)

(** 也就是说，对于每个 C 全局变量，[Vprog] 给出了它的
  名称及 C 类型。 *)

(* ================================================================= *)
(** ** sumarray 程序的证明 *)

(** 现在来证明 [f_sumarray]，即 [sumarray()] 函数的函数体，
   在全局语境 [(Vprog,Gprog)] 下满足 [sumarray_spec]。 *)
Lemma body_sumarray: semax_body Vprog Gprog f_sumarray sumarray_spec.

(** 这里 [f_sumarray] 是 [clightgen] 解析出的实际函数体
  （C 代码的 AST），你可以在 [sumarray.v] 中查看。
  你可以将 [body_sumarray] 理解为：在 [Vprog] 与
  [Gprog] 的语境下，函数体 [f_sumarray] 满足其规约
  [sumarray_spec]。需要这一语境，是因为 [sumarray] 函数可能会
  引用全局变量（由 [Vprog] 提供其类型），
  或调用全局函数（由 [Gprog] 提供其 API 规约）。 *)

(** 现在，来证明 [body_sumarray]。 *)

Proof.

(** 若你正将其作为静态文档阅读，不妨切换到常用的 Rocq 开发环境，
 在其中逐条策略地单步执行本章余下内容，并查看每一步的证明状态。 *)

(* ----------------------------------------------------------------- *)
(** *** start_function *)

(** 另见：VC.pdf 第 10 章（_start_function_）

 谓词 [semax_body] 陈述了函数体的霍尔三元组
 [Delta |- {Pre} c {Post}]，其中 [Pre] 与 [Post] 取自
 [funspec]，[c] 是函数体，类型语境 [Delta]
 则由全局类型语境叠加该函数的参数类型与局部变量类型计算得出。

 为证明该三元组，我们先使用策略 [start_function]，它负责处理一些
 简单的簿记工作，并列出待证的霍尔三元组。 *)

start_function. (* 在 semax_body 证明的开头总是这样做 *)

(** 线上方现在可见的部分假设包括：
  - [a, sh, contents, size]，直接取自 [sumarray_spec]
       的 WITH 子句；
  - [Delta_specs]，供 Floyd 证明策略查找
       全局函数规约的语境；
  - [Delta]，供 Floyd 查找局部与全局变量
       类型的语境；
  - [SH,H,H0]，恰好取自 [sumarray_spec] 前置条件的
       [PROP] 子句。
  此外，线上方还有两个【缩写】，即
  [POSTCONDITION] 与 [MORE_COMMANDS]，下文将予以介绍。 *)

(* ----------------------------------------------------------------- *)
(** *** 前向符号执行 *)

(** 另见：VC.pdf 第 11 章（_forward_）。

  我们通过【前向符号执行|Forward Symbolic Execution】进行霍尔逻辑证明。
  在这个函数体的开头，证明目标是关于语句
  [(i=0; ...more commands...)] 的一个【霍尔三元组|Hoare Triple】。
  在 [{P}(i=0;...more...){R}] 的前向霍尔逻辑证明中，
  我们可以先应用顺序规则：

    {P}(i=0;){Q}  {Q}(...more...){R}
    ---------------------------------
    {P}(i=0;...more...){R}

  假定我们能导出某个恰当的断言 [Q]。
  对于多种语句（【赋值|Assignment】、return、break、continue），
  [forward] 策略会采用最强后置条件风格的证明规则，自动导出 [Q]。
  现在让我们应用 [forward] 策略： *)

forward.  (* i = 0; *)

(** 观察当前证明目标的前置条件（即 [semax] 的第二个参数），
  它形如 [PROP(...) LOCAL(...) SEP(...)]。
  这一前置条件同时也是 [i=0;] 的【后置条件】，
  与 [i=0;] 的【前置条件】几乎相同，仅有一处变化：
  我们现在知道 [i] 等于 [0]，这在 [LOCAL] 部分
  表示为 [temp _i (Vint (Int.repr 0))]。 *)

Check 0.  (* : Z，即数学整数零。 *)
Check (Int.repr 0).  (* : int，即表示 0 的 32 位整数。 *)
Check (Vint (Int.repr 0)).  (* : val，即 CompCert 值的类型 *)
Check (temp _i (Vint (Int.repr 0))).  (* : localdef，即 LOCAL 断言的类型 *)

(* ----------------------------------------------------------------- *)
(** *** abbreviate、MORE_COMMANDS、POSTCONDITION

     在对一个大函数做前向符号执行（前向 Floyd/霍尔证明）时，
  你通常不希望在证明【子目标|Subgoal】中看到整个函数体。
  因此系统借助 Rocq 的【隐式参数|Implicit Arguments】机制，
  为你将部分内容缩写。 *)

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

    在任意 VST 证明状态中，只要可行，[hint] 策略都会打印一条建议，
  帮助你推进证明。在单步执行本章示例时，
  不妨在任意位置插入 [hint]，看看它会给出什么建议。 *)

hint.
(** 然后删掉这些【提示|Hint】！（它们会拖慢证明的重放速度。） *)

(** 这里的提示建议使用 [abbreviate_semax]，它会撤销
  我们刚才执行的 [unfold abbreviate]。其实这一步是可选的：
  若不执行 [abbreviate_semax]，下一个 [forward] 策略
  也会自动替我们完成。 *)

abbreviate_semax.
hint.
(** 这一次，提示建议我们试试「forward」。 *)

(* ----------------------------------------------------------------- *)
(** *** 前向执行另一条赋值语句。 *)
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

(** 循环不变式是一条断言，几乎总是写作
  带存在量词的形式 [EX...PROP(...)LOCAL(...)SEP(...)]。
  循环的每次迭代对应一种状态，由一个或多个迭代变量的
  不同取值刻画，而 [EX] 正是用来绑定这些值。

  [forward_while] 会留下四个子目标；这里我们用 [-] 标号
  来区分它们。 *)
- hint.
(** 第一个子目标是证明当前断言（前置条件）
  蕴含该循环不变式。 *)

(* ----------------------------------------------------------------- *)
(** *** 证明分离逻辑的蕴含式 *)

(** 另见：VC.pdf 第 15 章（_PROP LOCAL SEP_）与第
     16 章（_Entailments_）

  这个证明目标是一个【蕴含式|Entailment】，[ENTAIL Delta, P |-- Q]，
  意思是「在语境 [Delta] 下，任何满足 [P] 的状态也满足 [Q]。」

  在本例中，蕴含式右侧带有存在量词，表示
  存在某个值 [i]，使得（除其他条件外）
  [temp _i (Vint (Int.repr i))] 成立，即 C 变量 [_i]
  存有值 [i]。而蕴含式左侧给出
  [temp _i (Vint (Int.repr 0))]，即 C 变量 [_i] 存有 0。

  这类似于下面的情形： *)

Set Nested Proofs Allowed.
Goal forall (f: Z->Z) (x: Z), f(x)=0 -> exists i:Z, f(x)=i.
  intros.

(** 为证明这类目标，我们使用 Rocq 的 [exists] 策略
  来给出 [i] 的具体取值： *)
  exists 0.
  auto.
Qed.

(** 在分离逻辑的蕴含式中，可以使用 [Exists] 策略，
  为右侧 [EX] 所量化的变量提供一个具体取值： *)
  Exists 0.   (* 实例化 |-- 右侧的存在量词   *)

(** 注意 [i] 现在在右侧已被替换为 [0]。

   为证明蕴含式，我们通常用 [entailer!] 策略
   尽可能将其简化；在许多情况下，它还能直接
   完成证明。 *)

  entailer!.

(** 在本例中，[entailer!] 完全解决了目标；在其他情形下，
    它会留下若干子目标交由你证明。 *)

(* ----------------------------------------------------------------- *)
(** *** 对循环测试做类型检查 *)
- hint.
(** [forward_while] 的第二个子目标总是要证明
  循环测试表达式能够安全求值而不会崩溃，也就是说，
  它引用的所有变量均存在且已初始化，
  不会发生除以零等错误。

  我们称之为「类型检查条件」，由谓词 [tc_expr] 表示。
  本例中需要执行的是 while 循环测试 [i<n]，
  因此在蕴含式右侧可以看到
  [tc_expr Delta (! (_i < _n))]。

  这类 [tc_expr] 目标通常可由 [entailer!] 自动解决。 *)
  entailer!.

  (** 确实，这个子目标被解决了。 *)

(* ----------------------------------------------------------------- *)
(** *** 证明循环体保持循环不变式 *)
- hint.
(** [forward_while] 的第三个子目标是证明
    循环体保持循环不变式。
   我们必须对循环体进行前向符号执行。 *)

(** 另见：VC.pdf 第 17 章（_Array subscripts_） *)

(** 检视循环体开头的证明目标。线上方是变量 [i]，
    由 [forward_while] 从循环不变式中的存在量词 [EX i:Z]
    自动引入。

    循环体中的第一条 C 语句是数组下标访问
    [ _x = a[_i]; ]。为证明该语句，[forward]
    策略需要能够证明 [i] 未越界。
    但当我们尝试执行 [forward] 时，它失败了： *)

Fail forward. (* x = a[i]

    [forward] 失败，并提示我们需先使 [0 <= i < Zlength contents]
   可证。这条辅助事实有助于它证明数组下标 [i]
   在数组 [a] 的边界内。因此，我们需要断言并证明一条
   足以蕴含该条件的事实。

   线上方已有 [0<=i] 与 [i<size]，故若能证明
   [Zlength contents = size]，便已足够。遗憾的是，
   直接执行 [assert (Zlength contents = size)] 行不通，
   因为线上方缺乏足够信息来完成证明。 *)

(** 另见：VST.pdf 的 [assert_PROP] 一章

   证明 [Zlength contents = size] 所需的信息来自
   当前 [semax] 目标的【前置条件】。在前置条件中，我们有

   data_at sh (tarray tuint size) (map Vint (map Int.repr contents)) a

   [data_at] 谓词总是要求数组的「内容」列表长度
   恰好等于数组大小。

   要在断言中利用前置条件的事实，请使用 [assert_PROP]。 *)

assert_PROP (Zlength contents = size). {

(** 证明目标是一个蕴含式，当前前置条件在左，
    待证的命题在右。与往常一样，为证明蕴含式，
    我们使用 [entailer!] 策略来简化证明目标： *)

  entailer!.
(** 确实，[entailer!] 几乎完成了全部工作。若想了解
   [entailer!] 是如何做到的，可撤销上一步，改用这两个策略：
   [go_lower.  saturate_local.]
   [go_lower] 负责处理蕴含式的 PROP 与 LOCAL 部分；
   [saturate_local] 则从左侧的 [mpred] 中提取所有可推导出的
   命题事实，并将其置于线上方。本例中，线上方会出现
   [Zlength (unfold_reptype (map Vint (map Int.repr contents))) = size]，
   这正是我们所需的事实。 *)
  hint.
(** [hint] 提示可用 [list_solve] 解决当前目标
   [Zlength contents = Zlength (map Vint (map Int.repr contents))]。
   确实，[list_solve] 熟知 [Zlength, map, sublist,] 等
   列表算子之间的各种性质。

   或者，我们也可以「手工」解决该目标： *)
  do 2 rewrite Zlength_map. reflexivity.
}
hint.

(** 现在线上方已有 [Zlength contents = size]，我们可以用
   [forward] 推进该数组下标语句了。 *)
forward. (* [x = a[i];] *)

(** 接着用 [forward] 推进循环体的其余部分。 *)
forward. (* s += x; *)
forward. (* i++; *)

(** 另见：VC.pdf 第 18 章（_At the end of the loop body_） *)

(** 我们已到达循环体末尾，现在需要证明
   【当前前置条件】（即循环体的后置条件）蕴含循环不变式。 *)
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
(** 循环结束后，前置条件为循环不变式与
     循环测试否定的合取。 *)

(** 另见：VC.pdf 第 19 章（_Returning from a function_） *)

- hint.

(** 你总是可以用 [forward] 推进 [return] 语句，
  所得证明目标是一个蕴含式：当前前置条件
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

(** C 程序可以包含 extern 全局变量，既可带有显式初始化器，
  也可隐式初始化为零。由于它们驻留在内存中，
  需要用分离逻辑谓词来描述。这种谓词代表一种「资源」，
  通过函数规约前置条件与后置条件的 SEP 部分
  在函数之间传递。最初，所有全局变量资源
  都作为前置条件传入 [main] 函数，而内置算子 [main_pre]
  会通过检查程序的全部全局声明来计算 [main] 的这一前置条件。

  在本程序中，有一个全局变量，

    unsigned four[4] = {1,2,3,4};

  我们可以在当前证明目标的前置条件中看到它的 SEP 断言：

   data_at Ews (tarray tuint 4)
           (map Vint [Int.repr 1; Int.repr 2; Int.repr 3; Int.repr 4])
           (gv _four)
*)

(** 另见：VC.pdf 第 21 章（_Function calls_）

  现在我们可以证明函数调用 [s = sumarray(four,4);] 了。
  我们使用 [forward_call] 策略，并为其提供一个值元组作为实参，
  以实例化被调函数规约中的 WITH 子句。
  在 [DECLARE _sumarray] 中，[WITH] 子句写作
  [WITH a: val, sh : share, contents : list Z, size: Z]，
  因此 [forward_call] 的实参必须是类型为
  [(val * share * list Z * Z)] 的四元组。 *)
forward_call (*  s = sumarray(four,4); *)
  (gv _four, Ews, four_contents, 4).

(** [forward_call] 产生的子目标要求我们证明 [sumarray]
  前置条件的 PROP 部分。 *)

repeat constructor; computable.

(** 现在已完成该函数调用，可以继续前向执行
  return 语句了。 *)
forward. (* return s; *)
Qed.

(* ================================================================= *)
(** ** 把所有函数联结起来 *)

(** 另见：VC.pdf 第 22 章（_Tying all the functions together_）

  C 程序可以执行输入/输出操作，从而影响外部世界的状态。
  这一状态由 [Espec]（即「外部规约」）抽象描述。
  由于 sumarray 程序不涉及任何输入/输出，我们可以使用
  平凡的 [Espec]，并按如下方式将其提供给
  [semax_prog] 证明（见下文 [prog_correct] 引理）： *)

#[export] Existing Instance NullExtension.Espec.
(** 这是一个【类型类实例】。若你不熟悉类型类，
  不必担心，只需将其视为可忽略的「样板」即可。 *)

(** 若一个完整 C 程序中的所有函数均满足其函数规约，
  则该程序被证明是正确的。我们在 [Gprog] 定义中列出了所有
  这些函数（即我们依赖其规约的函数）。判断
  [semax_prog prog Vprog Gprog] 表示：「在 [varspecs] 为 [Vprog]、
  函数规约为 [Gprog] 的程序 [prog] 中，
  [Gprog] 所列出的每个函数都确实满足其规约。」 *)

Lemma prog_correct: semax_prog prog tt Vprog Gprog.
Proof.
prove_semax_prog.

semax_func_cons body_sumarray.
semax_func_cons body_main.
Qed.

(* ================================================================= *)
(** ** 额外推荐阅读 *)

(** 推荐：阅读 VC.pdf 第 23-49 章（直到_Pointer comparisons_） *)

(* 2026-12-06 15:12 *)
