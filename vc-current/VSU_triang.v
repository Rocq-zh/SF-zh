(** * VSU_triang: Triang 模块的 VSU 验证 *)

(** 本章我们构造 VSU，证明 [triang2.c]
  实现了 [Spec_triang] 中的规约。 *)

(* ================================================================= *)
(** ** 导入 *)

(**
  - 我们导入标准的 [floyd.proofauto] 与 [floyd.VSU]。
  - 本模块调用 [stack2.c] 中的函数，因此需要导入 [Spec_stack]。
  - 本模块实现 [TriangASI]，因此需要导入定义了它的 [Spec_triang]。
  - 本模块使用 [MallocFreeAPD]，但（不直接）使用 [MallocFreeASI]。
    它使用 [mem_mgr] 谓词，却不调用任何 malloc 或 free 函数。
    如果当初我们把 APD 与 ASI 定义在不同文件中，
    就只需导入其中之一。事实上，我们导入 [Spec_stdlib]。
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

(** **** Exercise: 3 stars, standard (Triang_private)

    为两个私有内部函数写【函数规约|funspec】，
    并把它们列在 [Triang_private] 中。提示：从 [Verif_triang]
    复制并改编，按需引入辅助定义（如 [decreasing]）。
    示例见 [VSU_stack] 中的 [Stack_private]。
 *)

Definition push_increasing_spec : ident * funspec
 (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Definition pop_and_add_spec  : ident * funspec
 (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Definition Triang_private : funspecs := [
  (* FILL IN HERE *)
  ].

(** [] *)

Definition Triang_imports : funspecs := StackASI M STACK.
Definition Triang_internals : funspecs := Triang_private ++ (TriangASI M).
Definition Triang_Gprog : funspecs := Triang_imports ++ Triang_internals.
Definition Triang_Vprog : varspecs.  mk_varspecs prog. Defined.

(** **** Exercise: 2 stars, standard (body_push_increasing) *)

(** 为 push_increasing 证明 semax_body 引理。
   你会想从你在 [Verif_triang] 的解答中
   复制定义与引理。 *)

Lemma body_push_increasing: semax_body Triang_Vprog Triang_Gprog
                         f_push_increasing push_increasing_spec.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (body_pop_and_add) *)

(** 为 pop_and_add 证明 semax_body 引理。
   你会想从你在 [Verif_triang] 的解答中
   复制定义与引理。 *)

Lemma body_pop_and_add: semax_body Triang_Vprog Triang_Gprog f_pop_and_add pop_and_add_spec.
(* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, standard (body_triang)

    证明 triang 函数的正确性。

   接近结尾时，你可能会遇到这个证明目标：
   [ stackrep STACK nil st |-- emp ]

   因为当前断言是
    [ ... SEP(mem_mgr M gv;  stackrep STACK nil st)  ]
   而 triang 的后置条件只包含
   [ ... SEP(mem_mgr M gv) ]。

  这说明规约与抽象实际上并不契合！有三种可能的解决办法：

  - 把 [triang] 的后置条件调整为 [...SEP(mem_mgr M gv; TT)]，
     这意味着 [triang] 被允许存在「空间泄漏」。
     也就是说，[triang] 可以分配它不释放的东西。
  - 在 StackAPD 的 Rocq 记录体中再加一个字段：
     [stackrep_nil: forall st, stackrep STACK [] st |-- emp]。
     它指定：无论栈的低层表示如何，
     空栈永远不占用内存。
     我们的 [stack2.c] 实现确实如此。
     但很容易想象出不满足这一点的其他栈实现。
     因此，这一设计选择限制了接口的通用性。
  - 给 Stack API 增加另一个函数 [freestack]，
     其前置条件或许为 [SEP(mem_mgr M gv; stackrep STACK st)]，
     后置条件为 [SEP(mem_mgr M gv)]。
     然后在 [triang] 函数末尾调用它。

   这些选择都是合理的软件工程设计决策。
   关键是必须做出【某种】选择，
   否则这组模块（stack、triang）就无法被验证。

   作为一种变通办法，你可以假定这条公理
   来完成 body_triang 的验证： *)

Axiom stackrep_nil: forall st, stackrep STACK [] st |-- emp.



Lemma body_triang: semax_body Triang_Vprog Triang_Gprog f_triang (triang_spec M).
(* FILL IN HERE *) Admitted.
(** [] *)

Definition TriangVSU: @VSU NullExtension.Espec nil Triang_imports
     ltac:(QPprog prog) (TriangASI M) emp.
Proof.
(** 有了 [body_push_increasing] 等的正确定义，这样就能行： *)
(* mkVSU prog Triang_internals.
 + solve_SF_internal body_push_increasing.
   solve_SF_internal body_push_increasing.
 + solve_SF_internal body_pop_and_add.
 + solve_SF_internal body_triang. *)
(* FILL IN HERE *) Admitted.

End Triang_VSU.

(* ================================================================= *)
(** ** 下一章：[VSU_stdlib] *)

(* 2026-11-26 15:15 *)
