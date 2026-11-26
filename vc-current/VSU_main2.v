(** * VSU_main2: 链接到 stdlib2 而非 stdlib *)

(**  本章我们把 stack/triang 程序与 stdlib2 链接，
  而非与 stdlib。stdlib2 是我们对
  malloc/free/exit 的内部实现；
  stdlib 把它们公理化为外部函数。

  两个程序使用完全相同的 main.c 程序：

#include <stddef.h>
#include "stdlib.h"
#include "stack2.h"
#include "triang2.h"

int main(void) {
  return triang(10);
}

  唯一的差别在 Makefile 中：
  Unix 的 [ld] 或 [cc] 命令用 stdlib2.o 而非 stdlib.o
  把程序链接在一起。

本章的 Rocq 代码与 [VSU_main] 中实际相同。
客户程序（main.c）本应对 stdlib 模块的
私有数据表示（等）一无所知。
唯一的差别是：有些地方写 [stdlib2] 而非 [stdlib]。

此外，我们演示一个新概念 restrictExports，
它是比 privatizeExports 更一般的机制。 *)

(* ################################################################# *)
(** * main 的 VSU *)

(** 本 VSU 有标准的前导部分： *)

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
   [stacktriangVSU1] 的【导出|Exports】列表
   以得到 [stacktriangVSU]。我们用
   [privatizeExports] 做到了这一点。
   但有时人们还_想_用别的方式限制 Exports 列表：
   用 funspec_sub 弱化某些【函数规约|funspec】，
   提供更多抽象，给客户更少的信息。

    在本 stack+triang+main 程序中，我们无需这样做，
    但仍演示这一过程。 *)

Check restrictExports. (* :  VSU E Imports p Exports GP -> funspecs -> Type *)

Check prove_restrictExports. (*
 : forall (v: VSU ?E ?Imports ?p ?Exports ?GP )
          (Exports': funspecs),
       list_norepet (map fst Exports') ->
       Forall (funspec_sub_in ?Exports) Exports' ->
       restrictExports v Exports'  *)

(** 给定 VSU v，[restrictExports v Exports']
   是一个新 VSU 的类型，其 Exports 列表
   已被替换为 Exports'。

  引理 [prove_restrictExports] 说：
  - Exports' 中没有任何重复标识符；且
  - 对 Exports' 中每个 (id,fspec')，
    Exports 中有某个 (id,fspec)，
    使 funspec_sub (fspec,fspec') 成立；
  - 那么就存在一个导出为 Exports' 的新 VSU。

  我们现在用它来构造 [stacktriangVSU]。  *)

Eval simpl in VSU_Exports stacktriangVSU1.  (* newstack, push, pop, triang *)

Lemma stacktriangVSU:
   restrictExports stacktriangVSU1
   (Spec_triang.TriangASI M).
Proof.
prove_restrictExports.
(** 此时我们必须为 TriangASI 中每个 (id,fspec')
  证明 [funspec_sub]。只有一个，即 [triang_spec]。
  所以只有一个带项目符号的子目标。
  这次 restrictExports 并未改动
  Exports 与 Exports' 之间的函数规约，
  所以可以用 [funspec_sub_refl] 证明它。 *)
- apply funspec_sub_refl.
Qed.

Eval hnf in VSU_Exports stacktriangVSU.  (* newstack, push, pop, triang *)

(** funspec_sub 调整与抽象 VSU 的更实质用法，
   见 Lennart Beringer 的〈Verified Software Units〉，
   ESOP'21。 *)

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
(* FILL IN HERE *) Admitted.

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

(* 2026-11-26 07:25 *)
