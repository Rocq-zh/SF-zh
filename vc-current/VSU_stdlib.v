(** * VSU_stdlib: malloc/free/exit 的公理化 *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.VSU.
Require Import VC.stdlib.
Require Import VC.Spec_stdlib.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.

(** 为外部公理化函数构造的【经验证软件单元|Verified Software Unit】（VSU）
  与其他 VSU 大体相同，唯一区别在于这里使用 [Axiom] 而非 [Definition] 和 [Lemma]。

  由于这个 VSU 不导入任何【抽象谓词声明|Abstract Predicate Declaration】（APD），
  因此不需要 [Section]。

  通常在此处，我们会构造一个 [M] 来说明 [mem_mgr] 谓词如何实现；
  但这里我们直接将其公理化： *)

Axiom M: MallocFreeAPD.

Axiom make_mem_mgr: forall gv, emp |-- mem_mgr M gv.

(** 通常在此处，我们会为模块导出的每个函数证明一条 [semax_body] 引理。
  但这里针对外部函数，我们使用 [body_lemma_of_funspec] 并将其写作公理： *)

Axiom body_malloc:
 forall {Espec: OracleKind} {cs: compspecs} ,
   VST.floyd.library.body_lemma_of_funspec EF_malloc (snd (malloc_spec_sz M)).

Axiom body_free:
 forall {Espec: OracleKind} {cs: compspecs} ,
   VST.floyd.library.body_lemma_of_funspec EF_free (snd (free_spec_sz M)).

Axiom body_exit:
 forall {Espec: OracleKind},
  VST.floyd.library.body_lemma_of_funspec
    (EF_external "exit" (mksignature (Xint :: nil) Xvoid cc_default))
    (snd (exit_spec)).

(* ================================================================= *)
(** ** 内部函数 *)

(** 本模块有一个内部（不导出）函数，因此照例须为它编写一个【函数规约|funspec】。
  该函数即 [placeholder]，它本身并无实际用途，唯一目的是迫使 [clightgen] 保留
  [malloc]、[free]、[exit] 的外部声明。由于没有人会调用 [placeholder()]，
  我们可以为它赋予一个前置条件为 [False] 的平凡函数规约。 *)

Notation placeholder_spec :=
  (* 这里用 Notation 而非 Definition 是为了绕过 VST bug #814 *)
    (_placeholder, vacuous_funspec (Internal f_placeholder)).

(* ================================================================= *)
(** ** 定义 VSU 的组成部分

    现在照常把这些部分拼合起来： *)

  Definition MF_ASI: funspecs := MallocFreeASI M.
  Definition MF_imported_specs:funspecs :=  nil.
  Definition MF_internal_specs: funspecs := placeholder_spec::MF_ASI.
  Definition MF_globals: globals -> mpred:= Spec_stdlib.mem_mgr M.
  Definition MFVprog : varspecs. mk_varspecs prog. Defined.
  Definition MFGprog: funspecs := MF_imported_specs ++ MF_internal_specs.

(* ################################################################# *)
(** * 构造组件与 VSU *)

(** 下文的 [solve_SF_external (body_malloc)] 需要这条引理。
     其基本作用是确保外部函数后置条件所保证的返回值，与该函数
     C 语言返回类型规定的调用约定严格兼容。
     这条引理的具体形式由下文 solve_SF_external 的证明目标导出。
 *)

Lemma semax_func_cons_malloc_aux {cs: compspecs} (gv: globals)
         (gx : genviron) (ret : option val) n:
 (EX x : val,
  (PROP ( )
   RETURN (x) SEP (mem_mgr M gv;
             if eq_dec x nullval
             then emp
             else malloc_token_sz M Ews n x * memory_block Ews n x))
    (make_ext_rval gx (rettype_of_type (tptr tvoid)) ret)) &&
  !! Builtins0.val_opt_has_rettype ret
     (rettype_of_type (tptr tvoid))
 |-- !! tc_option_val (tptr tvoid) ret.
Proof.
 intros.
 Intros p.
 rewrite <- insert_local.
 rewrite lower_andp.
 apply derives_extract_prop; intro.
 red in H0; unfold_lift in H0; destruct H0.
 destruct ret; try contradiction.
 unfold eval_id in H0; simpl in H0. subst v.
 if_tac. rewrite H0; entailer!.
 renormalize. entailer!.
 simpl. auto.
Qed.

  Definition MF_E : funspecs := MF_ASI.

(**  每个 VSU 都可以拥有私有全局变量，构成其「局部状态」。
  这条 [VSU_initializer] 引理指明了如何推理这些变量的初始值。
  不过 stdlib.c 模块不含任何全局变量，因此这里的 [initialize] 引理相当平凡。
  更有趣的例子见 [VSU_stdlib2.v] 中的 [initialize] 引理。 *)

Lemma initialize: VSU_initializer prog MF_globals.
Proof.
InitGPred_tac.
apply make_mem_mgr.
Qed.

(** 所有子组件都已就绪，现在可以把 VSU 打包起来： *)

Definition MallocFreeVSU: @VSU NullExtension.Espec
         MF_E MF_imported_specs ltac:(QPprog prog) MF_ASI MF_globals.
  Proof.
  mkVSU prog MF_internal_specs.
    - solve_SF_external (@body_malloc NullExtension.Espec CompSpecs).
       apply (semax_func_cons_malloc_aux gv gx ret n).
    - solve_SF_external (@body_free NullExtension.Espec CompSpecs).
    - solve_SF_external (@body_exit NullExtension.Espec).
    - apply initialize.
Qed.

(* ================================================================= *)
(** ** 下一章：[VSU_main] *)

(* 2026-12-06 05:50 *)
