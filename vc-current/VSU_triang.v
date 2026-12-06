(** * VSU_triang: Triang 模块的 VSU 验证 *)

(** 本章我们构造 VSU，证明 [triang2.c]
  实现了 [Spec_triang] 中的规约。 *)

(* ================================================================= *)
(** ** 导入 *)

(**
  - 我们导入标准的 [floyd.proofauto] 与 [floyd.VSU]。
  - 本模块调用 [stack2.c] 中的函数，因此需要导入 [Spec_stack]。
  - 本模块实现 [TriangASI]，因此需要导入定义该接口的 [Spec_triang]。
  - 本模块使用 [MallocFreeAPD]，但并不（直接）使用 [MallocFreeASI]。
    也就是说，它使用 [mem_mgr] 谓词，但不调用任何 malloc 或 free 函数。
    若当初将 APD 与 ASI 分别定义在不同文件中，则只需导入其中之一；
    在当前结构下，我们导入 [Spec_stdlib]。
  - 还必须导入 C 程序 [triang2]。
*)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.VSU.
Require Import VC.Spec_stdlib.
Require Import VC.Spec_stack.
Require Import VC.Spec_triang.
Require Import VC.triang2.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.

(* ================================================================= *)
(** ** VSU 的形参 *)

(** 照常，我们创建一个 Section，
  按导入的 APD 将 VSU 参数化。 *)

Section Triang_VSU.
Variable M: MallocFreeAPD.
Variable STACK: StackAPD.

(** **** 练习： 3 stars，标准 (Triang_private)

    为两个私有内部函数编写【函数规约|funspec】，
    并将其列在 [Triang_private] 中。提示：从 [Verif_triang]
    复制并改编，按需引入辅助定义（如 [decreasing]）。
    示例见 [VSU_stack] 中的 [Stack_private]。
 *)

Definition push_increasing_spec : ident * funspec
 (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition pop_and_add_spec  : ident * funspec
 (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition Triang_private : funspecs := [
  (* 在这里填写 *)
  ].

(** [] *)

Definition Triang_imports : funspecs := StackASI M STACK.
Definition Triang_internals : funspecs := Triang_private ++ (TriangASI M).
Definition Triang_Gprog : funspecs := Triang_imports ++ Triang_internals.
Definition Triang_Vprog : varspecs.  mk_varspecs prog. Defined.

(** **** 练习： 2 stars，标准 (body_push_increasing) *)

(** 为 push_increasing 证明 semax_body 引理。
   你可以从 [Verif_triang] 的解答中复制所需的定义与引理。 *)

Lemma body_push_increasing: semax_body Triang_Vprog Triang_Gprog
                         f_push_increasing push_increasing_spec.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (body_pop_and_add) *)

(** 为 pop_and_add 证明 semax_body 引理。
   你可以从 [Verif_triang] 的解答中复制所需的定义与引理。 *)

Lemma body_pop_and_add: semax_body Triang_Vprog Triang_Gprog f_pop_and_add pop_and_add_spec.
(* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (body_triang)

    证明 triang 函数的正确性。

   接近结尾时，你可能会遇到如下证明目标：
   [ stackrep STACK nil st |-- emp ]

   该目标的出现是因为当前断言为
    [ ... SEP(mem_mgr M gv;  stackrep STACK nil st)  ]
   而 triang 的后置条件仅包含
   [ ... SEP(mem_mgr M gv) ]。

  这说明规约与抽象实际上并不契合！有三种可能的解决办法：

  - 将 [triang] 的后置条件调整为 [...SEP(mem_mgr M gv; TT)]，
     这意味着允许 [triang] 存在「空间泄漏」，
     也就是说，[triang] 可以分配资源而不释放。
  - 在 StackAPD 的 Rocq 记录体中新增一个字段：
     [stackrep_nil: forall st, stackrep STACK [] st |-- emp]。
     该字段规定：无论栈的底层表示如何，空栈都不占用任何内存。
     尽管我们的 [stack2.c] 实现确实满足这一性质，
     但很容易想到其他不满足该性质的栈实现，
     因此这一设计选择限制了接口的通用性。
  - 为 Stack API 新增一个 [freestack] 函数，
     其前置条件可设为 [SEP(mem_mgr M gv; stackrep STACK st)]，
     后置条件为 [SEP(mem_mgr M gv)]，并在 [triang] 函数末尾调用该函数。

   以上任意一种选择都是合理的软件工程设计决策，
   但关键在于必须做出【某种】选择，
   否则这组模块（stack、triang）将无法通过验证。

   作为变通办法，你可以假定如下公理，
   以完成 body_triang 的验证： *)

Axiom stackrep_nil: forall st, stackrep STACK [] st |-- emp.



Lemma body_triang: semax_body Triang_Vprog Triang_Gprog f_triang (triang_spec M).
(* 在这里填写 *) Admitted.
(** [] *)

Definition TriangVSU: @VSU NullExtension.Espec nil Triang_imports
     ltac:(QPprog prog) (TriangASI M) emp.
Proof.
(** 正确定义 [body_push_increasing] 等引理后，以下证明即可通过： *)
(* mkVSU prog Triang_internals.
 + solve_SF_internal body_push_increasing.
   solve_SF_internal body_push_increasing.
 + solve_SF_internal body_pop_and_add.
 + solve_SF_internal body_triang. *)
(* 在这里填写 *) Admitted.

End Triang_VSU.

(* ================================================================= *)
(** ** 下一章：[VSU_stdlib] *)

(* 2026-12-06 15:12 *)
