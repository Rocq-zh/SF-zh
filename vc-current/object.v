From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.16".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "aarch64".
  Definition model := "default".
  Definition abi := "apple".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "object.c".
  Definition normalized := true.
End Info.

Definition ___builtin_annot : ident := 27%positive.
Definition ___builtin_annot_intval : ident := 28%positive.
Definition ___builtin_bswap : ident := 12%positive.
Definition ___builtin_bswap16 : ident := 14%positive.
Definition ___builtin_bswap32 : ident := 13%positive.
Definition ___builtin_bswap64 : ident := 11%positive.
Definition ___builtin_cls : ident := 36%positive.
Definition ___builtin_clsl : ident := 37%positive.
Definition ___builtin_clsll : ident := 38%positive.
Definition ___builtin_clz : ident := 15%positive.
Definition ___builtin_clzl : ident := 16%positive.
Definition ___builtin_clzll : ident := 17%positive.
Definition ___builtin_ctz : ident := 18%positive.
Definition ___builtin_ctzl : ident := 19%positive.
Definition ___builtin_ctzll : ident := 20%positive.
Definition ___builtin_debug : ident := 45%positive.
Definition ___builtin_expect : ident := 35%positive.
Definition ___builtin_fabs : ident := 21%positive.
Definition ___builtin_fabsf : ident := 22%positive.
Definition ___builtin_fmadd : ident := 39%positive.
Definition ___builtin_fmax : ident := 43%positive.
Definition ___builtin_fmin : ident := 44%positive.
Definition ___builtin_fmsub : ident := 40%positive.
Definition ___builtin_fnmadd : ident := 41%positive.
Definition ___builtin_fnmsub : ident := 42%positive.
Definition ___builtin_fsqrt : ident := 23%positive.
Definition ___builtin_membar : ident := 29%positive.
Definition ___builtin_memcpy_aligned : ident := 25%positive.
Definition ___builtin_sel : ident := 26%positive.
Definition ___builtin_sqrt : ident := 24%positive.
Definition ___builtin_unreachable : ident := 34%positive.
Definition ___builtin_va_arg : ident := 31%positive.
Definition ___builtin_va_copy : ident := 32%positive.
Definition ___builtin_va_end : ident := 33%positive.
Definition ___builtin_va_start : ident := 30%positive.
Definition ___compcert_i64_dtos : ident := 71%positive.
Definition ___compcert_i64_dtou : ident := 72%positive.
Definition ___compcert_i64_sar : ident := 83%positive.
Definition ___compcert_i64_sdiv : ident := 77%positive.
Definition ___compcert_i64_shl : ident := 81%positive.
Definition ___compcert_i64_shr : ident := 82%positive.
Definition ___compcert_i64_smod : ident := 79%positive.
Definition ___compcert_i64_smulh : ident := 84%positive.
Definition ___compcert_i64_stod : ident := 73%positive.
Definition ___compcert_i64_stof : ident := 75%positive.
Definition ___compcert_i64_udiv : ident := 78%positive.
Definition ___compcert_i64_umod : ident := 80%positive.
Definition ___compcert_i64_umulh : ident := 85%positive.
Definition ___compcert_i64_utod : ident := 74%positive.
Definition ___compcert_i64_utof : ident := 76%positive.
Definition ___compcert_va_composite : ident := 70%positive.
Definition ___compcert_va_float64 : ident := 69%positive.
Definition ___compcert_va_int32 : ident := 67%positive.
Definition ___compcert_va_int64 : ident := 68%positive.
Definition _a : ident := 58%positive.
Definition _bytes : ident := 10%positive.
Definition _head : ident := 53%positive.
Definition _i : ident := 48%positive.
Definition _insert : ident := 4%positive.
Definition _k : ident := 52%positive.
Definition _key : ident := 7%positive.
Definition _lookup : ident := 5%positive.
Definition _main : ident := 66%positive.
Definition _malloc : ident := 46%positive.
Definition _n1 : ident := 64%positive.
Definition _n2 : ident := 65%positive.
Definition _new : ident := 54%positive.
Definition _next : ident := 8%positive.
Definition _objdata : ident := 2%positive.
Definition _p : ident := 47%positive.
Definition _s1 : ident := 62%positive.
Definition _s2 : ident := 63%positive.
Definition _set : ident := 1%positive.
Definition _set_client : ident := 51%positive.
Definition _set_create_array : ident := 61%positive.
Definition _set_create_list : ident := 57%positive.
Definition _set_insert : ident := 49%positive.
Definition _set_insert_array : ident := 59%positive.
Definition _set_insert_list : ident := 55%positive.
Definition _set_lookup : ident := 50%positive.
Definition _set_lookup_array : ident := 60%positive.
Definition _set_lookup_list : ident := 56%positive.
Definition _setrep : ident := 3%positive.
Definition _setrep_array : ident := 9%positive.
Definition _setrep_list : ident := 6%positive.
Definition _t'1 : ident := 86%positive.
Definition _t'2 : ident := 87%positive.
Definition _t'3 : ident := 88%positive.
Definition _t'4 : ident := 89%positive.

Definition f_set_insert := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (Tstruct _set noattr))) :: (_i, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1,
                (tptr (Tfunction
                        ((tptr (tptr (Tstruct _setrep noattr))) :: tint ::
                         nil) tvoid cc_default))) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Efield
      (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
        (Tstruct _set noattr)) _insert
      (tptr (Tfunction
              ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil) tvoid
              cc_default))))
  (Scall None
    (Ederef
      (Etempvar _t'1 (tptr (Tfunction
                             ((tptr (tptr (Tstruct _setrep noattr))) ::
                              tint :: nil) tvoid cc_default)))
      (Tfunction ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
        tvoid cc_default))
    ((Eaddrof
       (Efield
         (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
           (Tstruct _set noattr)) _objdata (tptr (Tstruct _setrep noattr)))
       (tptr (tptr (Tstruct _setrep noattr)))) :: (Etempvar _i tint) :: nil)))
|}.

Definition f_set_lookup := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (Tstruct _set noattr))) :: (_i, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) ::
               (_t'2,
                (tptr (Tfunction
                        ((tptr (tptr (Tstruct _setrep noattr))) :: tint ::
                         nil) tint cc_default))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
          (Tstruct _set noattr)) _lookup
        (tptr (Tfunction
                ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil) tint
                cc_default))))
    (Scall (Some _t'1)
      (Ederef
        (Etempvar _t'2 (tptr (Tfunction
                               ((tptr (tptr (Tstruct _setrep noattr))) ::
                                tint :: nil) tint cc_default)))
        (Tfunction ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
          tint cc_default))
      ((Eaddrof
         (Efield
           (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
             (Tstruct _set noattr)) _objdata (tptr (Tstruct _setrep noattr)))
         (tptr (tptr (Tstruct _setrep noattr)))) :: (Etempvar _i tint) ::
       nil)))
  (Sreturn (Some (Etempvar _t'1 tint))))
|}.

Definition f_set_client := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (Tstruct _set noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Scall None
    (Evar _set_insert (Tfunction
                        ((tptr (Tstruct _set noattr)) :: tint :: nil) tvoid
                        cc_default))
    ((Etempvar _p (tptr (Tstruct _set noattr))) ::
     (Econst_int (Int.repr 3) tint) :: nil))
  (Ssequence
    (Scall None
      (Evar _set_insert (Tfunction
                          ((tptr (Tstruct _set noattr)) :: tint :: nil) tvoid
                          cc_default))
      ((Etempvar _p (tptr (Tstruct _set noattr))) ::
       (Econst_int (Int.repr 5) tint) :: nil))
    (Ssequence
      (Scall None
        (Evar _set_insert (Tfunction
                            ((tptr (Tstruct _set noattr)) :: tint :: nil)
                            tvoid cc_default))
        ((Etempvar _p (tptr (Tstruct _set noattr))) ::
         (Econst_int (Int.repr 3) tint) :: nil))
      (Ssequence
        (Ssequence
          (Scall (Some _t'1)
            (Evar _set_lookup (Tfunction
                                ((tptr (Tstruct _set noattr)) :: tint :: nil)
                                tint cc_default))
            ((Etempvar _p (tptr (Tstruct _set noattr))) ::
             (Econst_int (Int.repr 1) tint) :: nil))
          (Scall (Some _t'2)
            (Evar _set_lookup (Tfunction
                                ((tptr (Tstruct _set noattr)) :: tint :: nil)
                                tint cc_default))
            ((Etempvar _p (tptr (Tstruct _set noattr))) ::
             (Econst_int (Int.repr 3) tint) :: nil)))
        (Sreturn (Some (Ebinop Oadd (Etempvar _t'1 tint) (Etempvar _t'2 tint)
                         tint)))))))
|}.

Definition f_set_insert_list := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (tptr (Tstruct _setrep noattr)))) :: (_k, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_head, (tptr (Tstruct _setrep_list noattr))) ::
               (_new, (tptr (Tstruct _setrep_list noattr))) ::
               (_t'1, (tptr tvoid)) :: nil);
  fn_body :=
(Ssequence
  (Sset _head
    (Ederef
      (Ecast (Etempvar _p (tptr (tptr (Tstruct _setrep noattr))))
        (tptr (tptr (Tstruct _setrep_list noattr))))
      (tptr (Tstruct _setrep_list noattr))))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid) cc_default))
        ((Esizeof (Tstruct _setrep_list noattr) tulong) :: nil))
      (Sset _new
        (Ecast (Etempvar _t'1 (tptr tvoid))
          (tptr (Tstruct _setrep_list noattr)))))
    (Ssequence
      (Sassign
        (Efield
          (Ederef (Etempvar _new (tptr (Tstruct _setrep_list noattr)))
            (Tstruct _setrep_list noattr)) _key tint) (Etempvar _k tint))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _new (tptr (Tstruct _setrep_list noattr)))
              (Tstruct _setrep_list noattr)) _next
            (tptr (Tstruct _setrep_list noattr)))
          (Etempvar _head (tptr (Tstruct _setrep_list noattr))))
        (Sassign
          (Ederef (Etempvar _p (tptr (tptr (Tstruct _setrep noattr))))
            (tptr (Tstruct _setrep noattr)))
          (Ecast (Etempvar _new (tptr (Tstruct _setrep_list noattr)))
            (tptr (Tstruct _setrep noattr))))))))
|}.

Definition f_set_lookup_list := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (tptr (Tstruct _setrep noattr)))) :: (_k, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_head, (tptr (Tstruct _setrep_list noattr))) ::
               (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _head
    (Ederef
      (Ecast (Etempvar _p (tptr (tptr (Tstruct _setrep noattr))))
        (tptr (tptr (Tstruct _setrep_list noattr))))
      (tptr (Tstruct _setrep_list noattr))))
  (Ssequence
    (Swhile
      (Ebinop One (Etempvar _head (tptr (Tstruct _setrep_list noattr)))
        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Ssequence
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef (Etempvar _head (tptr (Tstruct _setrep_list noattr)))
                (Tstruct _setrep_list noattr)) _key tint))
          (Sifthenelse (Ebinop Oeq (Etempvar _t'1 tint) (Etempvar _k tint)
                         tint)
            (Sreturn (Some (Econst_int (Int.repr 1) tint)))
            Sskip))
        (Sset _head
          (Efield
            (Ederef (Etempvar _head (tptr (Tstruct _setrep_list noattr)))
              (Tstruct _setrep_list noattr)) _next
            (tptr (Tstruct _setrep_list noattr))))))
    (Sreturn (Some (Econst_int (Int.repr 0) tint)))))
|}.

Definition f_set_create_list := {|
  fn_return := (tptr (Tstruct _set noattr));
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_p, (tptr (Tstruct _set noattr))) :: (_t'1, (tptr tvoid)) ::
               nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid) cc_default))
      ((Esizeof (Tstruct _set noattr) tulong) :: nil))
    (Sset _p
      (Ecast (Etempvar _t'1 (tptr tvoid)) (tptr (Tstruct _set noattr)))))
  (Ssequence
    (Sassign
      (Efield
        (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
          (Tstruct _set noattr)) _objdata (tptr (Tstruct _setrep noattr)))
      (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
    (Ssequence
      (Sassign
        (Efield
          (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
            (Tstruct _set noattr)) _insert
          (tptr (Tfunction
                  ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
                  tvoid cc_default)))
        (Eaddrof
          (Evar _set_insert_list (Tfunction
                                   ((tptr (tptr (Tstruct _setrep noattr))) ::
                                    tint :: nil) tvoid cc_default))
          (tptr (Tfunction
                  ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
                  tvoid cc_default))))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
              (Tstruct _set noattr)) _lookup
            (tptr (Tfunction
                    ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
                    tint cc_default)))
          (Eaddrof
            (Evar _set_lookup_list (Tfunction
                                     ((tptr (tptr (Tstruct _setrep noattr))) ::
                                      tint :: nil) tint cc_default))
            (tptr (Tfunction
                    ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
                    tint cc_default))))
        (Sreturn (Some (Etempvar _p (tptr (Tstruct _set noattr)))))))))
|}.

Definition f_set_insert_array := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (tptr (Tstruct _setrep noattr)))) :: (_k, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_a, (tptr (Tstruct _setrep_array noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sset _a
    (Ederef
      (Ecast (Etempvar _p (tptr (tptr (Tstruct _setrep noattr))))
        (tptr (tptr (Tstruct _setrep_array noattr))))
      (tptr (Tstruct _setrep_array noattr))))
  (Sassign
    (Ederef
      (Ebinop Oadd
        (Efield
          (Ederef (Etempvar _a (tptr (Tstruct _setrep_array noattr)))
            (Tstruct _setrep_array noattr)) _bytes (tarray tuchar 100))
        (Etempvar _k tint) (tptr tuchar)) tuchar)
    (Econst_int (Int.repr 1) tint)))
|}.

Definition f_set_lookup_array := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr (tptr (Tstruct _setrep noattr)))) :: (_k, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_a, (tptr (Tstruct _setrep_array noattr))) ::
               (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sset _a
    (Ederef
      (Ecast (Etempvar _p (tptr (tptr (Tstruct _setrep noattr))))
        (tptr (tptr (Tstruct _setrep_array noattr))))
      (tptr (Tstruct _setrep_array noattr))))
  (Ssequence
    (Sset _t'1
      (Ederef
        (Ebinop Oadd
          (Efield
            (Ederef (Etempvar _a (tptr (Tstruct _setrep_array noattr)))
              (Tstruct _setrep_array noattr)) _bytes (tarray tuchar 100))
          (Etempvar _k tint) (tptr tuchar)) tuchar))
    (Sreturn (Some (Etempvar _t'1 tuchar)))))
|}.

Definition f_set_create_array := {|
  fn_return := (tptr (Tstruct _set noattr));
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_p, (tptr (Tstruct _set noattr))) ::
               (_a, (tptr (Tstruct _setrep_array noattr))) :: (_i, tint) ::
               (_t'2, (tptr tvoid)) :: (_t'1, (tptr tvoid)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid) cc_default))
      ((Esizeof (Tstruct _set noattr) tulong) :: nil))
    (Sset _p
      (Ecast (Etempvar _t'1 (tptr tvoid)) (tptr (Tstruct _set noattr)))))
  (Ssequence
    (Ssequence
      (Scall (Some _t'2)
        (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid) cc_default))
        ((Esizeof (Tstruct _setrep_array noattr) tulong) :: nil))
      (Sset _a
        (Ecast (Etempvar _t'2 (tptr tvoid))
          (tptr (Tstruct _setrep_array noattr)))))
    (Ssequence
      (Ssequence
        (Sset _i (Econst_int (Int.repr 0) tint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                           (Econst_int (Int.repr 100) tint) tint)
              Sskip
              Sbreak)
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Efield
                    (Ederef
                      (Etempvar _a (tptr (Tstruct _setrep_array noattr)))
                      (Tstruct _setrep_array noattr)) _bytes
                    (tarray tuchar 100)) (Etempvar _i tint) (tptr tuchar))
                tuchar) (Econst_int (Int.repr 0) tint)))
          (Sset _i
            (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
              tint))))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
              (Tstruct _set noattr)) _objdata
            (tptr (Tstruct _setrep noattr)))
          (Ecast (Etempvar _a (tptr (Tstruct _setrep_array noattr)))
            (tptr (Tstruct _setrep noattr))))
        (Ssequence
          (Sassign
            (Efield
              (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
                (Tstruct _set noattr)) _insert
              (tptr (Tfunction
                      ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
                      tvoid cc_default)))
            (Eaddrof
              (Evar _set_insert_array (Tfunction
                                        ((tptr (tptr (Tstruct _setrep noattr))) ::
                                         tint :: nil) tvoid cc_default))
              (tptr (Tfunction
                      ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil)
                      tvoid cc_default))))
          (Ssequence
            (Sassign
              (Efield
                (Ederef (Etempvar _p (tptr (Tstruct _set noattr)))
                  (Tstruct _set noattr)) _lookup
                (tptr (Tfunction
                        ((tptr (tptr (Tstruct _setrep noattr))) :: tint ::
                         nil) tint cc_default)))
              (Eaddrof
                (Evar _set_lookup_array (Tfunction
                                          ((tptr (tptr (Tstruct _setrep noattr))) ::
                                           tint :: nil) tint cc_default))
                (tptr (Tfunction
                        ((tptr (tptr (Tstruct _setrep noattr))) :: tint ::
                         nil) tint cc_default))))
            (Sreturn (Some (Etempvar _p (tptr (Tstruct _set noattr)))))))))))
|}.

Definition f_main := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := ((_s1, (tptr (Tstruct _set noattr))) ::
               (_s2, (tptr (Tstruct _set noattr))) :: (_n1, tint) ::
               (_n2, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, (tptr (Tstruct _set noattr))) ::
               (_t'1, (tptr (Tstruct _set noattr))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _set_create_list (Tfunction nil (tptr (Tstruct _set noattr))
                                 cc_default)) nil)
      (Sset _s1 (Etempvar _t'1 (tptr (Tstruct _set noattr)))))
    (Ssequence
      (Ssequence
        (Scall (Some _t'2)
          (Evar _set_create_array (Tfunction nil (tptr (Tstruct _set noattr))
                                    cc_default)) nil)
        (Sset _s2 (Etempvar _t'2 (tptr (Tstruct _set noattr)))))
      (Ssequence
        (Ssequence
          (Scall (Some _t'3)
            (Evar _set_client (Tfunction
                                ((tptr (Tstruct _set noattr)) :: nil) tint
                                cc_default))
            ((Etempvar _s1 (tptr (Tstruct _set noattr))) :: nil))
          (Sset _n1 (Etempvar _t'3 tint)))
        (Ssequence
          (Ssequence
            (Scall (Some _t'4)
              (Evar _set_client (Tfunction
                                  ((tptr (Tstruct _set noattr)) :: nil) tint
                                  cc_default))
              ((Etempvar _s2 (tptr (Tstruct _set noattr))) :: nil))
            (Sset _n2 (Etempvar _t'4 tint)))
          (Sreturn (Some (Ebinop Osub (Etempvar _n1 tint) (Etempvar _n2 tint)
                           tint)))))))
  (Sreturn (Some (Econst_int (Int.repr 0) tint))))
|}.

Definition composites : list composite_definition :=
(Composite _set Struct
   (Member_plain _objdata (tptr (Tstruct _setrep noattr)) ::
    Member_plain _insert
      (tptr (Tfunction
              ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil) tvoid
              cc_default)) ::
    Member_plain _lookup
      (tptr (Tfunction
              ((tptr (tptr (Tstruct _setrep noattr))) :: tint :: nil) tint
              cc_default)) :: nil)
   noattr ::
 Composite _setrep_list Struct
   (Member_plain _key tint ::
    Member_plain _next (tptr (Tstruct _setrep_list noattr)) :: nil)
   noattr ::
 Composite _setrep_array Struct
   (Member_plain _bytes (tarray tuchar 100) :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_cls,
   Gfun(External (EF_builtin "__builtin_cls"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tint :: nil) tint cc_default)) ::
 (___builtin_clsl,
   Gfun(External (EF_builtin "__builtin_clsl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tlong :: nil) tint cc_default)) ::
 (___builtin_clsll,
   Gfun(External (EF_builtin "__builtin_clsll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tlong :: nil) tint cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_malloc, Gfun(External EF_malloc (tulong :: nil) (tptr tvoid) cc_default)) ::
 (_set_insert, Gfun(Internal f_set_insert)) ::
 (_set_lookup, Gfun(Internal f_set_lookup)) ::
 (_set_client, Gfun(Internal f_set_client)) ::
 (_set_insert_list, Gfun(Internal f_set_insert_list)) ::
 (_set_lookup_list, Gfun(Internal f_set_lookup_list)) ::
 (_set_create_list, Gfun(Internal f_set_create_list)) ::
 (_set_insert_array, Gfun(Internal f_set_insert_array)) ::
 (_set_lookup_array, Gfun(Internal f_set_lookup_array)) ::
 (_set_create_array, Gfun(Internal f_set_create_array)) ::
 (_main, Gfun(Internal f_main)) :: nil).

Definition public_idents : list ident :=
(_main :: _set_create_array :: _set_lookup_array :: _set_insert_array ::
 _set_create_list :: _set_lookup_list :: _set_insert_list :: _set_client ::
 _set_lookup :: _set_insert :: _malloc :: ___builtin_debug ::
 ___builtin_fmin :: ___builtin_fmax :: ___builtin_fnmsub ::
 ___builtin_fnmadd :: ___builtin_fmsub :: ___builtin_fmadd ::
 ___builtin_clsll :: ___builtin_clsl :: ___builtin_cls ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___compcert_i64_umulh :: ___compcert_i64_smulh :: ___compcert_i64_sar ::
 ___compcert_i64_shr :: ___compcert_i64_shl :: ___compcert_i64_umod ::
 ___compcert_i64_smod :: ___compcert_i64_udiv :: ___compcert_i64_sdiv ::
 ___compcert_i64_utof :: ___compcert_i64_stof :: ___compcert_i64_utod ::
 ___compcert_i64_stod :: ___compcert_i64_dtou :: ___compcert_i64_dtos ::
 ___compcert_va_composite :: ___compcert_va_float64 ::
 ___compcert_va_int64 :: ___compcert_va_int32 :: nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


