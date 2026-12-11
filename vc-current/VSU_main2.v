(** * VSU_main2: 链接到 stdlib2 而非 stdlib *)

(**  本章中，我们将 stack/triang 程序与 stdlib2 链接，
  而非 stdlib。stdlib2 是我们对 malloc/free/exit
  的内部实现，而 stdlib 则将它们公理化为外部函数。

  两个程序使用完全相同的 main.c 源码：

#include <stddef.h>
#include "stdlib.h"
#include "stack2.h"
#include "triang2.h"

int main(void) {
  return triang(10);
}

  唯一的差别在于 Makefile：
  Unix 的 [ld] 或 [cc] 命令会用 stdlib2.o 而非 stdlib.o
  来链接程序。

本章的 Rocq 代码与 [VSU_main] 中的几乎完全相同，
因为客户程序（main.c）本就无需了解 stdlib 模块的
私有数据表示等内部细节。唯一的差别在于，
部分位置写的是 [stdlib2] 而非 [stdlib]。

此外，我们还将介绍一个新概念 restrictExports，
它是比 privatizeExports 更通用的机制。 *)

(* ################################################################# *)
(** * main 的 VSU *)

(** 本 VSU 采用标准的前导部分： *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.VSU.
Require Import VC.main2.
Require VC.stdlib2 VC.stack2 VC.triang2.
Require VC.Spec_stdlib VC.Spec_stack VC.Spec_triang.

Require VC.VSU_stdlib2 VC.VSU_stack VC.VSU_triang.
#[export] Instance Compspecs: compspecs. make_compspecs VC.main2.prog. Defined.

Definition M : Spec_stdlib.MallocFreeAPD := VSU_stdlib2.M.
Definition STACK : Spec_stack.StackAPD := VSU_stack.STACK M.

Time Definition stacktriangVSU1 := ltac:(linkVSUs
         (VSU_stack.StackVSU M) (VSU_triang.TriangVSU M STACK)).
   (* 1.98 seconds to 6  seconds  *)

(* ================================================================= *)
(** ** 调整 VSU 导出的另一种方式 *)

(** 回想在 [VSU_main] 中，我们需要限制
   [stacktriangVSU1] 的【导出|Exports】列表，
   以得到 [stacktriangVSU]，当时使用的是 [privatizeExports]。
   但有时我们【还】想以另一种方式限制 Exports 列表：
   用 funspec_sub 弱化部分【函数规约|funspec】，
   从而提高抽象程度（向客户暴露更少信息）。

    在这个 stack+triang+main 程序中，我们其实无需这样做，
    但仍借此演示一下该过程。 *)

Check restrictExports. (* :  VSU E Imports p Exports GP -> funspecs -> Type *)

Check prove_restrictExports. (*
 : forall (v: VSU ?E ?Imports ?p ?Exports ?GP )
          (Exports': funspecs),
       list_norepet (map fst Exports') ->
       Forall (funspec_sub_in ?Exports) Exports' ->
       restrictExports v Exports'  *)

(** 给定 VSU v，[restrictExports v Exports']
   表示一个新 VSU 的类型，其 Exports 列表已替换为 Exports'。

  引理 [prove_restrictExports] 表明：
  - 若 Exports' 中不含重复标识符，且
  - 对 Exports' 中的每个 (id,fspec')，Exports 中都存在
    某个 (id,fspec) 使 funspec_sub (fspec,fspec') 成立，
  - 则存在一个导出列表为 Exports' 的新 VSU。

  下面我们用它来构造 [stacktriangVSU]。 *)

Eval simpl in VSU_Exports stacktriangVSU1.  (* newstack, push, pop, triang *)

Lemma stacktriangVSU:
   restrictExports stacktriangVSU1
   (Spec_triang.TriangASI M).
Proof.
prove_restrictExports.
(** 此时，我们需要为 TriangASI 中的每个 (id,fspec')
  证明 [funspec_sub]。其中只有 [triang_spec] 这一个条目，
  因此只有一个带项目符号的子目标。由于此次使用 restrictExports 时
  并未修改 Exports 与 Exports' 之间的函数规约，
  我们可以直接用 [funspec_sub_refl] 完成证明。 *)
- apply funspec_sub_refl.
Qed.

Eval hnf in VSU_Exports stacktriangVSU.  (* newstack, push, pop, triang *)

(** 关于用 funspec_sub 调整和抽象 VSU 的更多实际用法，
   请参阅 Lennart Beringer 发表于 ESOP'21 的论文
   「Verified Software Units」。 *)

(* ================================================================= *)
(** ** 关于 restrictExports 的题外话结束 *)

Time Definition coreVSU :=
   privatizeExports
   ltac:(linkVSUs stacktriangVSU VSU_stdlib2.MallocFreeVSU)
  [stdlib._malloc; stdlib._free; stdlib._exit] .

Time Definition whole_prog := ltac:(QPlink_progs (QPprog prog) (VSU_prog coreVSU)).
(** [main] 的函数规约与 [VSU_main] 中的完全一样。 *)

Definition main_spec :=
 DECLARE _main
 WITH gv: globals
 PRE [ ] main_pre whole_prog tt gv
 POST[ tint ]
    PROP()
    RETURN (Vint (Int.repr 55))
    SEP(TT).

Definition Vprog: varspecs := QPvarspecs whole_prog.

Definition Main_imports: funspecs := Spec_triang.TriangASI M.
Definition Main_Gprog : funspecs := Main_imports ++ [main_spec].

Lemma body_main: semax_body Vprog Main_Gprog f_main main_spec.
(** 与 [VSU_main] 中 [body_main] 的证明相同。 *)
(* 在这里填写 *) Admitted.

Definition MainComp:  MainCompType nil ltac:(QPprog prog) coreVSU whole_prog (snd main_spec) emp.
Proof.
mkComponent prog.
solve_SF_internal body_main.
Qed.

Lemma WholeComp: WholeCompType coreVSU MainComp.
Proof. proveWholeComponent. Qed.

Lemma WholeProgSafe: WholeProgSafeType WholeComp tt.
Proof. proveWholeProgSafe. Qed.

Eval red in WholeProgSafeType WholeComp tt.

(* 2026-12-11 18:10 *)
