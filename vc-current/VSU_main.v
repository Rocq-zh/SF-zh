(** * VSU_main: 把所有 VSU 与 main VSU 链接在一起 *)

(** 本文件给出「main」函数的 VSU。
  它还展示如何把所有 VSU 链接在一起，
  构成一个完整的经验证程序。

  在 VST 的分离逻辑中，[main()] 函数很特殊：
  其前置条件的 SEP 子句包含【所有】模块的【所有】全局变量。

  在本例（stdlib/stack/triang/main）中这不太明显，
  因为这些模块都没有全局变量。但一般而言，
  每个模块有自己的「extern」或「static」全局变量，
  经过初始化或默认零初始化。
  它们构成程序的【初始足迹|Initial Footprint】
  （分离逻辑意义下）。

  我们或许会期待每个模块这样管理自己的全局变量。
  它把自己的某个子集当作「带有隐藏表示的私有数据」。
  这里的模块即每个 .c 文件，也即每个 VSU。
  模块的客户可以用一个抽象谓词，
  即【抽象谓词声明|Abstract Predicate Declaration】（APD），来指称它。

  [mem_mgr] 谓词恰好扮演这个角色。
  它是 malloc/free 系统管理其
  【空闲链表|free list】所用数据结构的一种抽象。
  当我们写

     Precondition: PROP ... LOCAL ... SEP(mem_mgr M gv; other_stuff)
       p = malloc(n);
     Precondition: PROP ... LOCAL ... SEP(data_at ...; mem_mgr M gv; other_stuff)

  后置条件中的 [mem_mgr M gv] 与前置条件中的不同：
  它表示空闲链表的【一个不同状态】
  （其中已移除一项）。

  在 VST 中验证任何程序时，main 的前置条件
  （写作 [main_pre]）包含所有这些全局变量。
  VSU 的 [start_function] 策略负责把这些变量
  抽象成各模块特有的 APD。你会看到，
  它用的是每个 VSU 随附的 mkInitPred 引理。 *)

(* ################################################################# *)
(** * main 的 VSU *)

(** 本 VSU 有标准的前导部分： *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.VSU.
Require Import VC.main2.
Require VC.stdlib VC.stack2 VC.triang2.
Require VC.Spec_stdlib VC.Spec_stack VC.Spec_triang.
(* ================================================================= *)
(** ** main 函数的函数规约 *)

(** main 的函数规约涉及所有模块
    全部全局变量的初始值。
    因此在写 [main_spec] 之前，
    我们必须把所有模块链接成一个程序。 *)

(** 首先，引入我们已构造的 VSU。 *)
Require VC.VSU_stdlib VC.VSU_stack VC.VSU_triang.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.

(** 那些 VSU 由
  【抽象谓词定义|Abstract Predicate Definitions】（APD）参数化：
  - [M]，malloc/free 库的内部数据表示；
  - [STACK]，stack 模块的内部数据表示。
  例如 StackVSU 由 M 参数化，
  而 TriangVSU 由 M 与 STACK 参数化。

  但现在要链接整个程序。
  我们必须用各自 VSU 中定义的实际表示
  来实例化这些形参： *)

Definition M : Spec_stdlib.MallocFreeAPD := VSU_stdlib.M.
Definition STACK : Spec_stack.StackAPD := VSU_stack.STACK M.
Definition stackVSU := VSU_stack.StackVSU M.
Definition triangVSU := VSU_triang.TriangVSU M STACK.
(** 每个 VSU 有
  - [Externs]：完全外部于整个 C 程序的函数。
               例如系统调用，以及我们不会在 VST 中证明的
               汇编语言函数。这些函数的规约是【公理】。
               （但可参阅 Mansky 等人 2020 年的
               〈Connecting Higher-Order Separation Logic to a
               First-Order Outside World〉，看这些公理
               如何能在 Rocq 中作为定理被证明。）
  - [Imports]：外部于【本】模块、但将在其他 VSU 中被证明的
               函数；[Imports] 列表说明我们对它们
               假定了哪些函数规约。
  - [Exports]：本模块导出的函数，
               其函数规约由证明保证。
  - [G]：模块【内部】函数的函数规约。
         这些函数不导出，也不被其他模块使用。
         我们不必「公布」它们的函数规约；
         它们只为支持导出函数的 [semax_body] 证明而存在。
         因此 [G] 列表是 VSU 私有的，
         由 Rocq 的不透明机制隐藏。

  让我们查看 StackVSU 与 TriangVSU 的
  【外部函数|Externs】、【导入|Imports】与【导出|Exports】： *)

Eval hnf in VSU_Externs stackVSU.   (* nil *)
Eval hnf in VSU_Imports stackVSU.   (* malloc, free, exit *)
Eval hnf in VSU_Exports stackVSU.   (* newstack, push, pop *)

Eval hnf in VSU_Externs triangVSU.   (* nil *)
Eval hnf in VSU_Imports triangVSU.   (* newstack, push, pop *)
Eval hnf in VSU_Exports triangVSU.   (* triang *)

(** 我们把 [stackVSU] 与 [triangVSU] 链接起来，
  构成 [stacktriangVSU1]： *)

Definition stacktriangVSU1 := ltac:(linkVSUs stackVSU triangVSU).

(** 链接 VSU 时，若 C=linkVSUs(A,B)，
   则 C 的 Imports 是 A 与 B 的 Imports 的并集，
   【减去】 A 与 B 已定义的函数（以及 externs）。
   所以例如 newstack、push、pop 被 triangVSU 导入，
  但它们不在 stacktriangVSU 的 Imports 中，
   因为它们由 stackVSU 提供。

  类似地，C 的 Exports 是 A 与 B 的 Exports 的并集。 *)

Eval simpl in VSU_Externs stacktriangVSU1.  (* nil *)
Eval simpl in VSU_Imports stacktriangVSU1.  (* malloc, free, exit *)
Eval simpl in VSU_Exports stacktriangVSU1.  (* newstack, push, pop, triang *)

(** 若把 stack+triang 视为一个模块，
   那么客户视角是什么？
  （提示：客户是 main.c，那么 main() 调用哪些函数？）
  客户计算 N 的三角形数。因此本模块
   不应把 [newstack,push,pop] 导出给客户；
   它只应导出 [triang]。那些 stack 函数
   只是为了支持 triang 函数而存在。

  为了构造只导出 triang 的 stack+triang VSU，
  我们从 stacktriangVSU1 出发，
  把想要对客户隐藏的三个函数私有化。
  如下： *)

Definition stacktriangVSU :=
 privatizeExports stacktriangVSU1
  [stack2._newstack; stack2._push; stack2._pop].

(** 做完之后，我们可以查看这个新 VSU 的导出： *)

Eval simpl in VSU_Exports stacktriangVSU.   (* triang *)

(** 接下来，查看 MallocFreeVSU：  *)

Eval hnf in VSU_Externs VSU_stdlib.MallocFreeVSU.  (* malloc, free, exit *)
Eval hnf in VSU_Imports VSU_stdlib.MallocFreeVSU.  (* nil *)
Eval hnf in VSU_Exports VSU_stdlib.MallocFreeVSU.  (* malloc, free, exit *)

(** 这里学到一件事（读 VSU_stdlib.v 也能知道）：
   malloc、free、exit 是【外部】函数。
   我们正在验证的整个 C 程序内并未实现它们。
   一旦 MallocFree 模块（stdlib.c）重新导出它们，
   客户（如 stackVSU）就把它们当作普通的 Imports 对待，
   不知道其中的差别。  *)

(**  我们把 stacktriangVSU 与 MallocFreeVSU 链接起来。
    privateExports 这一步可以同时做，
    无需单独的 Definition。 *)

Time Definition coreVSU :=
   privatizeExports
   ltac:(linkVSUs stacktriangVSU VSU_stdlib.MallocFreeVSU)
  [stdlib._malloc; stdlib._free; stdlib._exit] .

Eval simpl in VSU_Externs coreVSU.  (* malloc, free, exit *)
Eval simpl in VSU_Imports coreVSU.  (* nil *)
Eval simpl in VSU_Exports coreVSU.  (* triang *)

(** 我们称之为「核心」VSU 是有具体原因的：
   它是除 main() 之外的一切。
   我们必须特殊对待 main()。
   [main] 函数接收所有全局变量的初始值，
   包括其他模块中的变量。
   这只是分离逻辑刻画这些变量的方式所带来的特点。

   所以「做法」是这样的：
   先构造包含除 main 之外一切的 coreVSU；
   再构造包含 main 在内的整个程序 whole_prog： *)

Time Definition whole_prog := ltac:(QPlink_progs (QPprog prog) (VSU_prog coreVSU)).

(** 关于 whole_prog 的要点是，
   它包含每个全局变量的初始化器，【包括】 main。

   [main] 的函数规约应有前置条件 [main_pre p z gv]，其中
  - [p] 是程序（例如链接在一起的所有 .c 文件）；
  - [z] 是刻画外部世界初始状态的【外部神谕|External Oracle】；
  - [gv] 是通常的全局变量映射。

 我们的 stacktriang 程序不与外部世界交互。
 因此外部神谕的类型可取 [unit]，[z] 可用 [tt]。
 也就是说，我们一直在本程序的所有 VSU 中
 使用 NullExtension.Espec 作为 Espec，
 且 [@OK_ty NullExtension.Espec = tt]。

 定义 [main_pre p z gv] 计算出一个分离逻辑 mpred，
 刻画程序 [p] 中所有已初始化的全局变量。

 本例中 [main_spec] 的后置条件表明
 它返回第 10 个三角形数。 *)

Definition main_spec :=
 DECLARE _main
 WITH gv: globals
 PRE [ ] main_pre whole_prog tt gv
 POST[ tint ]
    PROP()
    RETURN (Vint (Int.repr 55))
    SEP(TT).

(** 我们即将证明 [semax_body V G f_main main_spec]，
   其中 [f_main] 来自 main.c 的函数体，
   main_spec 就是上面的函数规约。 *)

Locate f_main.  (* VC main2.f_main *)

(** 为了证明 semax_body，我们需要 CompSpecs
  （它是 @semax_body 的一个隐式形参）。
  我们照常从 VC.main2.prog 计算它，
   就像在任何模块中那样。  *)
#[export] Instance Compspecs: compspecs. make_compspecs VC.main2.prog. Defined.

(** 要在上面那些 [Require] 语句【之后】构造这个 [Instance]，
 这一点很重要；这样类型类解析找到的才是这个 [compspecs] 实例，
 而非 [VSU_stdlib.CompSpecs]、[VSU_stack.CompSpecs] 等。 *)

(** [body_main] 引理将需要一个 Vprog，
   本例中它必须是整个程序的 [varspecs]： *)

Definition Vprog: varspecs := QPvarspecs whole_prog.

(** main 的 Gprog 照常是本模块所有函数的函数规约
    加上本模块的 Imports。 *)

Definition Main_imports: funspecs := Spec_triang.TriangASI M.
Definition Main_Gprog : funspecs := Main_imports ++ [main_spec].

(* ################################################################# *)
(** * body_main 的证明 *)

(** [main] 的 [semax_body] 证明与其他证明【几乎】一样，
  只是在 [start_function] 之前我们执行
  [pose proof Core_VSU]。这向 [start_function] 发出信号：
  它可以使用 [Core_VSU] 中的 [mkInitPred] 引理
  来处理所有全局变量 *)

Lemma body_main: semax_body Vprog Main_Gprog f_main main_spec.
Proof.
pose coreVSU.
start_function.
fold M.  (* 见下方「习题：删除」了解为何需要这一步 *)

(** 现在前置条件的 SEP 子句是
  [ (Spec_stdlib.mem_mgr M gv; has_ext tt) ]

 一般而言，每个带状态谓词的 VSU 对应一个子句。
  另有一个 [has_ext] 子句刻画外部世界。
  在本不做 I/O 的程序中，外部世界是平凡的，
  由单元值 [tt] 刻画。
  本程序中只有一个模块有状态谓词，
  即带 [mem_mgr] 谓词的 [stdlib] 模块。
  它是被 [start_function] 放进 SEP 子句的，
  由 [pose proof Core_VSU] 发出信号。 *)

(** 现在照常证明函数体的正确性。先对 [triang] 函数
  执行 [forward_call(XX)]。实参 XX 取决于你在
  [Spec_triang] 的 [triang_spec] 的
  WITH 子句中放了什么。 *)
(* FILL IN HERE *) Admitted.

(** 习题：完成 [body_main] 的证明后，
   回去删掉 [body_main] 顶部附近的 [fold M]，
   一直删到 [forward_call] 刚结束之处。
   你大概会在这里看到一条额外的证明义务，
   它可用 (fold M; cancel) 证明。
   这说明了为何 [fold M] 在函数顶部有用。 *)

(* ################################################################# *)
(** * 主组件与整体组件 *)

(** 这里有几个不同的概念（与类型）：
  - [Clight.program]   是 clightgen 产生的 Clight 程序的
                【抽象语法树|Abstract Syntax Tree】（AST）；
  - [QP.program]  是该 AST 的另一个版本，
                 在 Rocq 中计算链接起来更高效；
  - [Component] 是关于某个 QP.program 的一组正确性证明
                （与其他性质证明）；
  - [VSU] 是一个 [Component]。它的内部函数规约
       由 Rocq 的抽象机制（sigT）隐藏，
       且组件的 varspecs 处于标准形式。

  与普通模块不同，我们不把 main.c
  （或包含 main() 的模块）变成 VSU。
  它不太标准：它导入所有其他模块的「varspecs」
  （即全局变量初始化器规约）。
  我们构造一个 [Component]。 *)

Definition MainComp:  MainCompType nil ltac:(QPprog prog) coreVSU whole_prog (snd main_spec) emp.
Proof.
mkComponent prog.
(** 现在对 Main 模块中的每个函数，
    我们都有一个 solve_SF_internal，
    正如（对普通组件）[mkVSU] 之后那样。 *)
- solve_SF_internal body_main.
Qed.

(** MainCompType（上方）的实参是，
    -  nil，Main 的 Externs，
                  以防 main() 直接调用某些系统调用
                  （本例中没有）；
    - (QPprog prog)，main.c 程序，
    - coreVSU，除 main.c 外整个程序的 VSU；
    - whole_prog，包含 main.c+core 的整个程序；
    - snd main_spec，main 函数的函数规约；
    - emp，对 main.c 所有全局变量的分离逻辑刻画
                     （本例中没有）。
*)

(** 构造好 Main 组件后，我们把它与 coreVSU 链接，
    构成与整个程序对应的【组件|Component】。 *)

Lemma WholeComp: WholeCompType coreVSU MainComp.
Proof. proveWholeComponent. Qed.

(* ################################################################# *)
(** * 可靠性！ *)

Import SeparationLogicSoundness.VericMinimumSeparationLogic.CSHL_Defs.
Require Import VST.veric.SequentialClight.

(** VST 的程序逻辑相对于 Clight 的操作语义
   被证明是可靠的。这意味着：
  - 若你在 VST 中证明某程序满足其规约，写作
       [@semax_prog Espec CompSpecs prog init V G]
  - 那么（在 CompCert Clight 的操作语义中）
       它将按照该规约行事。 *)

About semax_prog.   (*
   semax_prog : forall {Espec : OracleKind},
          compspecs -> Clight.program -> OK_ty -> varspecs -> funspecs -> Prop *)

(** [semax_prog] 基本上是说，prog 中所有函数体
       都满足它们在 G 中的函数规约。
       另外还有其他一些有用的附加条件。 *)

(** 只要对某个程序证明了 [semax_prog]，
 就可以应用下面的可靠性定理，证明它运行正确： *)
Check whole_program_sequential_safety_ext.

(** 这条定理陈述很复杂。主要前提是
   -  [semax_prog prog initial_oracle V G]
   意为「你已证明程序正确」。
   主要结论是
   -  [step_lemmas.dry_safeN ...]
   意为「程序安全运行，按规约与其外部环境正确交互」。

   我们想从 VSU 系统得到这样一个证明：
   把所有 VSU（与 MainComponent）链接得到的 C 程序
   满足 [semax_prog]。
   定理如下： *)

Lemma WholeProgSafe: WholeProgSafeType WholeComp tt.
Proof.  proveWholeProgSafe. Qed.

(** 展开 WholeProgSafeType 就能看到刚刚证明了什么： *)

Eval red in (WholeProgSafeType WholeComp tt).
(*   {G : funspecs
       | semax_prog (prog_of_component WholeComp) tt (QPvarspecs whole_prog) G} *)

(** 换言之，存在一个完整的函数规约集合 [G]，
    它覆盖程序中所有函数。
    与 WholeComponent 对应的 Clight 程序据此被证明正确。
    现在我们可以应用 [whole_program_sequential_safety_ext]，
    得到程序运行正确的推论。 *)

(* ================================================================= *)
(** ** 下一章：[VSU_stdlib2] *)

(* 2026-11-26 15:15 *)
