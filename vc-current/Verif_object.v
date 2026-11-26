(** * Verif_object: How to verify an object-oriented program *)

(** Object-oriented programs allow several different implementations to satisfy the
  same interface.  Depending on the programming language, these interfaces may be
  called "classes" and the implementations may be "instances" or "subclasses".
  The "objects" have "method pointers" that lead to the implementations of individual API
   elements; when calling a method, fetching these pointers is called "dynamic method lookup".
  Each "object" has local data, called "instance variables";  the type of this data may
   differ between different instances of the same class, and the method implementations
  (pointed to by the method-pointers) know how to interpret instance-specific representation.

  Typical class-based languages group the method-pointers into a "method table",
  but this is just an optimization and is not fundamentally necessary.
  There are also higher-order functional programming languages, such as
  Scheme, OCaml, and Standard ML, that have _function closures_; a closure
  has a "code pointer" (that is, one single method-pointer) and an "environment"
  (that is, the instance variables).  That is, function-closures are a kind of object.

  In a typical object-oriented language, these mechanisms are baked into the language.
  The C programming language has no baked-in object system; instead, you can
   "roll your own" object system using structures and function pointers.

   This chapter demonstrate how to reason in VST about classes, instances, method-pointers,
   and client programs in a very simple roll-your-own object system in C.  The same
   techniques generalize to more sophisticated object systems, including those with
   method tables and inheritance. *)

(** **** Standard preamble. *)
Require VC.Preface. (* Check for the right version of VST *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import VC.nonexpansive.  (* Won't need to import this after VST 2.17 *)
Require Import VC.object.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.

(* ================================================================= *)
(** ** An object-oriented C program *)

(** Here is a very simple object-oriented programming pattern in C.  The C program
  [object.c] implements the class "set of small integers", along with two instances of the
  class (one instance based on linked lists, one based on arrays) and a client program.
  In this demonstration we put all these components in the same .c file;
   a more realistic example would use the VSU system (in addition to the object-orientation
   techniques shown here) to verify an implementation divided into separate files
  (a file/module for each item in this bullet list):
 - Class interface: class structure and abstract representation type along with
       convenience functions to call the methods [set_insert], [set_lookup].
 - Client function [set_client] parametrized by a point to any object in the class
 - Instance [list] of the class, implementing the O-O interface using linked lists
 - Instance [array] of the class, implementing the O-O interface using arrays
 - Main function, that creates two instances (one of each kind) and calls the client function on each.
*)

(** Class interface: class structure [struct set], abstract representation type [struct setrep],
   and convenience functions that clients can use to do dynamic method lookup + call.

/* object.c:  Demonstration of object-oriented programming in C */

#include <stddef.h>
extern void * malloc (size_t n);

struct setrep;  /* abstract struct for instance-specific representation */

/* Every set has a data-pointer and two method-pointers */
struct set {
  struct setrep *objdata;
  void ( *insert)(struct set *s, int k);  /* Insert k into s, where 0 <= k < 100 */
  int ( *lookup)(struct set *s, int k);   /* Test membership, where 0 <= k < 100 */
};

/* Convenience functions to call the methods */

void set_insert(struct set *p, int i) {
  ( *(p->insert))(p, i);
}

int set_lookup(struct set *p, int i) {
  return ( *(p->lookup))(p, i);
}

  Example of a client function.  Given an already created instance [p],
  insert the elements 3, then 5, then 3 again (idempotently),
  then lookup 1 (returning 0) and 3 (returning 1); then return their sum (0+1=1).

/* Example client function */
int set_client(struct set *p) {
  set_insert(p,3);
  set_insert(p,5);
  set_insert(p,3);
  return set_lookup(p,1) + set_lookup(p,3);
}

  An instance of the class using a linked list to represent a set.

struct setrep_list {int key; struct setrep_list *next;};

void set_insert_list(struct set *p, int k) {
  struct setrep_list *head = (struct setrep_list * )(p->objdata);
  struct setrep_list *new = (struct setrep_list * )malloc(sizeof *new);
  new->key=k;
  new->next=head;
  p->objdata = (struct setrep* )new;
}

int set_lookup_list(struct set *p, int k) {
  struct setrep_list *head = (struct setrep_list * )(p->objdata);
  while (head!=NULL) {
    if (head->key==k) return 1;
    head=head->next;
  }
  return 0;
}

struct set *set_create_list(void) {
  struct set *p = (struct set * )malloc(sizeof (struct set));
  p->objdata=NULL;
  p->insert= &set_insert_list;
  p->lookup= &set_lookup_list;
  return p;
}

 An instance of the class using an array to represent a set.

#define N 100
struct setrep_array {
  unsigned char bytes[N];
};

void set_insert_array(struct set *p, int k) {
  struct setrep_array *a = (struct setrep_array * )(p->objdata);
  a->bytes[k]=1;
}

int set_lookup_array(struct set *p, int k) {
  struct setrep_array *a = (struct setrep_array * )(p->objdata);
  return a->bytes[k];
}

struct set *set_create_array(void) {
  struct set *p = (struct set * )malloc(sizeof (struct set));
  struct setrep_array *a = (struct setrep_array * )malloc(sizeof *a);
  int i;
  for (i=0; i<N; i++) a->bytes[i]=0;
  p->objdata = (struct setrep* )a;
  p->insert= &set_insert_array;
  p->lookup= &set_lookup_array;
  return p;
}

The main function: create two instances, run the client on each one,
   and (since the clients should agree on the answer) return 0.

/* main function */
int main(void) {
  struct set *s1 = set_create_list();
  struct set *s2 = set_create_array();
  int n1 = set_client(s1);
  int n2 = set_client(s2);
  return n1-n2;
}
*)

(* ================================================================= *)
(** ** Supporting definitions *)

(** The funspec for malloc is a simplified version of the one described in the [Verif_stack] chapter *)
Definition simple_malloc_spec  :=
 DECLARE _malloc
 WITH t:type, gv: globals
 PRE [ size_t ]
    PROP (0 <= sizeof t <= Ptrofs.max_unsigned;
          complete_legal_cosu_type t = true;
          natural_aligned natural_alignment t = true)
    PARAMS (Vptrofs (Ptrofs.repr (sizeof t)))
    SEP (mem_mgr gv)
 POST [ tptr tvoid ] EX p:_,
    PROP ()
    RETURN (p)
    SEP (mem_mgr gv; data_at_ Ews t p).

(** We start with some convenience definitions: *)
Definition set_t := Tstruct _set noattr.
Definition setrep_t := Tstruct _setrep noattr.
Definition setrep_list_t := Tstruct _setrep_list noattr.
Definition setrep_array_t := Tstruct _setrep_array noattr.

Lemma data_at_tptr_whatever: forall sh t1 t2 q p,
  is_pointer_or_null q ->
  data_at sh (tptr t1) q p = data_at sh (tptr t2) q p.
Proof.
intros.
destruct q; try contradiction.
red in H.
destruct Archi.ptr64; try contradiction. subst.
rewrite <- !data_at_nullptr; auto.
-
rewrite <- !data_at_int_or_ptr_ptr; auto.
Qed.

(* ================================================================= *)
(** ** The specification *)

(* ----------------------------------------------------------------- *)
(** *** An opaque constant

    This program manages sets of small integers, that is, [0 <= k < 100].
     We define N=100 as an "opaque constant"; see the Opaque Constants chapter of the
    reference manual VC.pdf [Appel 2015a] (in Bib.v) or see the [Hashfun] chapter. *)
Definition N : Z := proj1_sig (opaque_constant 100).
Definition N_eq : N=100 := proj2_sig (opaque_constant _).
Hint Rewrite N_eq : rep_lia.

(** Why not just say,  [Definition N := 100.]  ?
   Because our verification will often use terms such as [Zrepeat Vundef N],
  and if you apply [simpl] to that, it will expand to a long list of [Vundef]s,
  which slows things down immensely.  So the "opaque constant" trick is just
  to avoid undesired unfoldings, while allowing the [rep_lia] tactic access to the value. *)

(* ----------------------------------------------------------------- *)
(** *** Functional model of the array representation

    The C program has two instances of the "set" class, both related to the same
  functional model, the standard set-theoretic [Z->bool].

 The "array" instance represents the set of small integers by an array of 100 bytes, where the [i]th byte
   is nonzero iff the [i] is in the set.

  Because [data_at]'s standard functional model of an array is a list of vals, we define [eval_array]
   to relate [Z->bool] to [list val]. *)

Fixpoint eval_array (i: Z) (n: nat) (f: Z -> bool) : list val :=
 match n with O => nil | (S n') => Val.of_bool (f i) :: eval_array (i+1) n' f end.

(** We have some useful lemmas about [eval_array]: *)

(** **** Exercise: 2 stars, standard (update_eval_array) *)
Lemma update_eval_array: forall n f k,
 0 <= k < Z.of_nat n ->
 upd_Znth k (eval_array 0 n f) (Val.of_bool true) =
 eval_array 0 n (fun k' => orb (k' =? k) (f k')).
(** This one is straightforward though not completely trivial. *)
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (Znth_eval_array) *)
Lemma Znth_eval_array: forall n f k,
  0 <= k < Z.of_nat n ->  Znth k (eval_array 0 n f) = Val.of_bool (f k).
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (eval_array_emptyset) *)
Lemma eval_array_emptyset: forall n,
 0 <= n ->
eval_array 0 (Z.to_nat n) (fun _ : Z => false) = Zrepeat Vfalse n.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** Representation relation: array_data_rep *)

(** As usual, we relate a C data structure to its functional model using a
   memory-predicate (mpred) called a "representation relation" *)

Definition array_data_rep (v: Z->bool) (p: val) : mpred :=
  data_at Ews setrep_array_t (eval_array 0 (Z.to_nat N) v) p.

(* ================================================================= *)
(** ** Linked list representation of sets *)

(** We start with the usual separation-logic predicate for linked lists. *)
Fixpoint listrep (il: list Z) (p: val) : mpred :=
 match il with
 | i::il' => EX y: val,
        data_at Ews setrep_list_t (Vint (Int.repr i),y) p *
	listrep il' y
 | nil => !! (p = nullval) && emp
 end.

(** As usual, proof automation for user-defined separation predicates works better
  if you disable automatic simplification, as follows: *)
Arguments listrep il p : simpl never.

(** As usual, we should populate the Hint databases
    [saturate_local] and [valid_pointer]. *)

(** **** Exercise: 1 star, standard (set_listrep_properties)

    See if you can remember how to prove these or look again
  at [Verif_reverse] to see how it's done. *)
Lemma listrep_local_prop: forall il p, listrep il p |--
        !! (is_pointer_or_null p  /\ (p=nullval <-> il=nil)).
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve listrep_local_prop : saturate_local.

Lemma listrep_valid_pointer:
  forall il p,
   listrep il p |-- valid_pointer p.
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve listrep_valid_pointer : valid_pointer.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** Representation relation: list_data_rep *)

Definition list_data_rep (f: Z -> bool) (p: val) :=
  EX al: list Z,
   !! (Forall (fun i => 0 <= i < N) al /\ forall i, f i = true <-> In i al) &&
  listrep al p.

(* ----------------------------------------------------------------- *)
(** *** array_data_rep and list_data_rep have the same Rocq type, on purpose *)

(**  We deliberately ensure that the type signatures of list_data_rep and array_data_rep are the same.
  This will allow us to generalize later. *)
Remark data_rep_types:
   ltac:(match type of list_data_rep with ?t => exact t end) =
   ltac:(match type of array_data_rep with ?t => exact t end).
Proof. reflexivity. Qed.

(* ================================================================= *)
(* ** Function specifications *)

Definition set_insert_array_spec : ident * funspec :=
  DECLARE _set_insert_array
  WITH obj: val, f: Z -> bool, k: Z, p: val, gv: globals
  PRE [ tptr (tptr setrep_t) , tint ]
    PROP(0 <= k < N)
    PARAMS (obj; Vint (Int.repr k)) GLOBALS(gv)
    SEP(data_at Ews (tptr setrep_t) p obj;
             array_data_rep f p;
             mem_mgr gv)
  POST [ tvoid ]
   EX p',
    PROP(is_pointer_or_null p')
    RETURN ()
    SEP (data_at Ews (tptr setrep_t) p' obj;
             array_data_rep (fun k' => orb (Z.eqb k' k) (f k')) p';
             mem_mgr gv).

Definition set_lookup_array_spec : ident * funspec :=
  DECLARE _set_lookup_array
  WITH obj: val, f: Z -> bool, k: Z, p: val
  PRE [ tptr (tptr setrep_t) , tint ]
    PROP(0 <= k < N)
    PARAMS (obj; Vint (Int.repr k))
    SEP(data_at Ews (tptr setrep_t) p obj;
             array_data_rep f p)
  POST [ tint ]
    PROP()
    RETURN ( Val.of_bool (f k) )
    SEP (data_at Ews (tptr setrep_t) p obj;
             array_data_rep f p).

Definition set_insert_list_spec : ident * funspec :=
  DECLARE _set_insert_list
  WITH obj: val, f: Z -> bool, k: Z, p: val, gv: globals
  PRE [ tptr (tptr setrep_t) , tint ]
    PROP(0 <= k < N)
    PARAMS (obj; Vint (Int.repr k)) GLOBALS(gv)
    SEP(data_at Ews (tptr setrep_t) p obj;
             list_data_rep f p;
             mem_mgr gv)
  POST [ tvoid ]
   EX p',
    PROP(is_pointer_or_null p')
    RETURN ()
    SEP (data_at Ews (tptr setrep_t) p' obj;
             list_data_rep (fun k' => orb (Z.eqb k' k) (f k')) p';
             mem_mgr gv).

Definition set_lookup_list_spec : ident * funspec :=
  DECLARE _set_lookup_list
  WITH obj: val, f: Z -> bool, k: Z, p: val
  PRE [ tptr (tptr setrep_t) , tint ]
    PROP(0 <= k < N)
    PARAMS (obj; Vint (Int.repr k))
    SEP(data_at Ews (tptr setrep_t) p obj;
             list_data_rep f p)
  POST [ tint ]
    PROP()
    RETURN ( Val.of_bool (f k) )
    SEP (data_at Ews (tptr setrep_t) p obj;
             list_data_rep f p).

(** Look how similar the array and list "insert" funspecs are:
  if only [array_data_rep] were equal to [list_data_rep] (which is not the case!)
  then they would be identical. *)
Remark insert_specs_similar: array_data_rep = list_data_rep ->
   snd set_insert_array_spec = snd set_insert_list_spec.
Proof.
intros; simpl; rewrite H; reflexivity.
Qed.

Remark lookup_specs_similar: array_data_rep = list_data_rep ->
   snd set_lookup_array_spec = snd set_lookup_list_spec.
Proof.
intros; simpl; rewrite H; reflexivity.
Qed.

(** You may have noticed that the C function [set_insert_list] uses [malloc],
  and therefore in the funspec [set_insert_list_spec] we need [mem_mgr gv] and [GLOBALS(gv)].
  Because [set_insert_array] doesn't use [malloc], one might think that its funspec would not
  need [mem_mgr gv] and [GLOBALS(gv)], but we need to ensure that the funspecs are similar,
  so we artificially included those dependencies in  [set_insert_array_spec]. *)

(** **** Exercise: 1 star, standard (set_insert_array_body) *)
Lemma set_insert_array_body: forall Gprog, semax_body Vprog Gprog f_set_insert_array set_insert_array_spec.
Proof.
intros.
start_function.
unfold array_data_rep.
assert_PROP (isptr p) by entailer!.
rewrite (data_at_tptr_whatever Ews setrep_t setrep_array_t) by auto.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (set_lookup_array_body) *)
Lemma set_lookup_array_body: forall Gprog, semax_body Vprog Gprog f_set_lookup_array set_lookup_array_spec.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (set_insert_list_body) *)
Lemma set_insert_list_body: semax_body Vprog [simple_malloc_spec] f_set_insert_list set_insert_list_spec.
Proof.
intros.
start_function.
unfold list_data_rep.
Intros al.
assert_PROP (is_pointer_or_null p) by entailer!.
rewrite (data_at_tptr_whatever Ews setrep_t setrep_list_t) by auto.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (set_lookup_list_body) *)
Lemma set_lookup_list_body: forall Gprog, semax_body Vprog Gprog f_set_lookup_list set_lookup_list_spec.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** Warm-up: Almost object-oriented, lacking parametrization by representation predicate *)

Module Not_General_Enough.
(** As a warm-up exercise, before proving the object-oriented version in full generality,
   let us prove it with function-pointers specialized to the array representation.
   An instance of class [set] is represented by a 3-word struct, with a data-pointer and
   two method-pointers.  If there is to be only one instance, i.e., the array instance,
   we can write something like this: *)

Definition set_obj (v: Z->bool) (obj: val) :=
  EX p: val, EX insert: val, EX lookup: val,
  !! is_pointer_or_null p &&
  func_ptr' (snd set_insert_array_spec) insert *
  func_ptr' (snd set_lookup_array_spec) lookup *
  data_at Ews set_t (p,(insert,lookup)) obj *
  array_data_rep v p.

Definition set_create_array_spec : ident * funspec :=
 DECLARE _set_create_array
 WITH gv : globals
 PRE [ ]
   PROP ()
   PARAMS () GLOBALS(gv)
   SEP (mem_mgr gv)
 POST [ tptr set_t ]
  EX obj: val,
   PROP ()
   RETURN (obj)
   SEP (set_obj (fun _ => false) obj; mem_mgr gv).

Definition set_insert_spec :=
 DECLARE _set_insert
 WITH obj: val, f: Z -> bool, k: Z, gv: globals
 PRE [ tptr set_t , tint ]
   PROP (0 <= k < N)
   PARAMS (obj;  Vint (Int.repr k)) GLOBALS(gv)
   SEP (set_obj f obj; mem_mgr gv)
 POST [ tvoid ]
   PROP() RETURN()
   SEP (set_obj (fun k' => orb (Z.eqb k' k) (f k')) obj; mem_mgr gv).

Definition set_lookup_spec :=
 DECLARE _set_lookup
 WITH obj: val, f: Z -> bool, k: Z
 PRE [ tptr set_t , tint ]
   PROP (0 <= k < N)
   PARAMS (obj;  Vint (Int.repr k))
   SEP (set_obj f obj)
 POST [ tint ]
   PROP() RETURN(Val.of_bool (f k))
   SEP (set_obj f obj).

Definition set_client_spec :=
 DECLARE _set_client
 WITH obj: val, gv: globals
 PRE [ tptr set_t ]
   PROP ()
   PARAMS (obj) GLOBALS(gv)
   SEP (set_obj (fun _ => false) obj; mem_mgr gv)
 POST [ tint ]
   PROP() RETURN (Vint (Int.repr 1)) SEP(mem_mgr gv; TT).

Definition Gprog := [simple_malloc_spec;
                                  set_insert_array_spec; set_lookup_array_spec; set_create_array_spec;
                                  set_insert_list_spec; set_lookup_list_spec;
                                  set_insert_spec; set_lookup_spec; set_client_spec].

(* ----------------------------------------------------------------- *)
(** ***  Now prove this not-quite-object-oriented version. *)

(** **** Exercise: 2 stars, standard (set_create_array_body_warmup) *)
Lemma set_create_array_body: semax_body Vprog Gprog f_set_create_array set_create_array_spec.
Proof.
start_function.
forward_call (set_t, gv).
Intros p.
forward_call (setrep_array_t, gv).
Intros a.
pose (allfalse := Zrepeat (Val.of_bool false) N : reptype setrep_array_t).
apply semax_seq' with   (PROP ( )
   LOCAL (temp _i (Vint (Int.repr N)); temp _a a; temp _p p; gvars gv)
   SEP (mem_mgr gv; data_at_ Ews set_t p;
   data_at Ews setrep_array_t allfalse a))%assert.
-
(* FILL IN HERE *) admit.
-
subst MORE_COMMANDS; unfold abbreviate.
forward.
make_func_ptr _set_insert_array.
make_func_ptr _set_lookup_array.
change (func_ptr' _ (gv _set_lookup_array))
  with (func_ptr' (snd set_lookup_array_spec) (gv _set_lookup_array)).
change (func_ptr' _ (gv _set_insert_array))
  with (func_ptr' (snd set_insert_array_spec) (gv _set_insert_array)).
forward.
forward.
forward.
Exists p.
unfold set_obj, array_data_rep.
Exists a (gv _set_insert_array) (gv _set_lookup_array).
entailer!!.
rewrite eval_array_emptyset by rep_lia.
apply derives_refl.
(* FILL IN HERE *) Admitted.
(** [] *)

Lemma set_insert_body: semax_body Vprog Gprog f_set_insert set_insert_spec.
Proof.
start_function.
unfold set_obj.
Intros p insert lookup.
assert_PROP (field_compatible set_t (DOT _objdata) obj) as Hobj by  entailer!.
forward.
forward_call (obj, f, k, p, gv).
unfold_data_at (data_at Ews set_t _ _).
rewrite field_at_data_at'.
simpl nested_field_type. simpl offset_val.
rewrite isptr_offset_val_zero; auto with field_compatible.
Intros.
fold setrep_t.
cancel.
Intros p'.
assert_PROP (isptr p') as Hp' by (unfold array_data_rep; entailer!).
entailer!!.
unfold set_obj.
Exists p' insert lookup.
entailer!!.
unfold_data_at (data_at Ews set_t _ obj).
cancel.
rewrite field_at_data_at'.
simpl.
entailer!!.
Qed.

(** **** Exercise: 2 stars, standard (set_lookup_body_warmup) *)
Lemma set_lookup_body: semax_body Vprog Gprog f_set_lookup set_lookup_spec.
(* FILL IN HERE *) Admitted.
(** [] *)

Lemma set_client_body: semax_body Vprog Gprog f_set_client set_client_spec.
Proof.
start_function.
forward_call.
forward_call.
forward_call.
forward_call.
forward_call.
forward.
cancel.
Qed.

(* ----------------------------------------------------------------- *)
(** *** Now we run into the problem.

    As advertised, this approach is not general enough:  The definition of [set_obj] does
   not permit any representation other than [array_data_rep].  For example, if we try to prove
    [set_create_list], things won't work. *)

Definition set_create_list_spec : ident * funspec :=
 DECLARE _set_create_list
 WITH gv : globals
 PRE [ ]
   PROP ()
   PARAMS () GLOBALS(gv)
   SEP (mem_mgr gv)
 POST [ tptr set_t ]
  EX obj: val,
   PROP ()
   RETURN (obj)
   SEP (set_obj (fun _ => false) obj; mem_mgr gv).

Lemma set_create_list_body: semax_body Vprog Gprog f_set_create_list set_create_list_spec.
Proof.
start_function.
make_func_ptr _set_insert_list.
make_func_ptr _set_lookup_list.
change (func_ptr' _ (gv _set_lookup_list))
  with (func_ptr' (snd set_lookup_list_spec) (gv _set_lookup_list)).
change (func_ptr' _ (gv _set_insert_list))
  with (func_ptr' (snd set_insert_list_spec) (gv _set_insert_list)).
forward_call (set_t, gv).
Intros p.
forward.
forward.
forward.
forward.
Exists p.
entailer!!.
unfold set_obj.
Exists nullval.
Exists (gv _set_insert_list) (gv _set_lookup_list).
assert (emp |-- list_data_rep (fun _ => false) nullval).
  unfold list_data_rep. Exists (@nil Z). unfold listrep; entailer!!. intros; split; intro. discriminate. contradiction.
sep_apply H1.
entailer!!.
pull_right (list_data_rep (fun _ : Z => false) nullval).
pull_left (func_ptr' (snd set_insert_list_spec) (gv _set_insert_list)).
repeat apply sepcon_derives.
(** At this point, we run into a dead end.
  - The funspecs don't match, that is, [snd set_insert_list_spec <> snd set_insert_array_spec]
  - The data representations don't match, that is,  [list_data_rep <> array_data_rep]
 Therefore, we need a more general definition of [set_obj].
*)
Abort.

End Not_General_Enough.

(* ================================================================= *)
(** ** Parametrizing obj_rep by an abstract data_rep predicate *)

(** The solution to this problem is to parameterize the [set_obj] predicate by
  a predicate for the internal (instance-specific) data representation.  We will
  define the type of such data-rep predicates as, *)

Definition set_data_rep : Type := (Z -> bool) -> val -> mpred.

Check array_data_rep : set_data_rep.
Check list_data_rep : set_data_rep.

(** Now we take our previous definitions of [set_insert_array_spec] and [set_insert_list_spec],
  and factor out the set data representation: *)

Definition set_insert_method_spec (setrep: set_data_rep): funspec :=
  WITH obj: val, f: Z -> bool, k: Z, p: val, gv: globals
  PRE [ tptr (tptr setrep_t) , tint ]
    PROP(0 <= k < N)
    PARAMS (obj; Vint (Int.repr k)) GLOBALS(gv)
    SEP(data_at Ews (tptr setrep_t) p obj;
             setrep f p;
             mem_mgr gv)
  POST [ tvoid ]
   EX p',
    PROP(is_pointer_or_null p')
    RETURN ()
    SEP (data_at Ews (tptr setrep_t) p' obj;
             setrep (fun k' => orb (Z.eqb k' k) (f k')) p';
             mem_mgr gv).

(**  And the same for the lookup method: *)

Definition set_lookup_method_spec (setrep: set_data_rep) : funspec :=
  WITH obj: val, f: Z -> bool, k: Z, p: val
  PRE [ tptr (tptr setrep_t) , tint ]
    PROP(0 <= k < N)
    PARAMS (obj; Vint (Int.repr k))
    SEP(data_at Ews (tptr setrep_t) p obj;
             setrep f p)
  POST [ tint ]
    PROP()
    RETURN ( Val.of_bool (f k) )
    SEP (data_at Ews (tptr setrep_t) p obj;
             setrep f p).

(** We can now make a more useful statement than the remark [insert_specs_similar] above,
   which after all has the form [False -> ...] and is therefore vacuous. *)
Remark set_insert_list_type_remark:
   snd set_insert_list_spec = set_insert_method_spec list_data_rep.
Proof. reflexivity. Qed.

Remark set_lookup_list_type_remark:
   snd set_lookup_list_spec = set_lookup_method_spec list_data_rep.
Proof. reflexivity. Qed.

Remark set_insert_array_type_remark:
   snd set_insert_array_spec = set_insert_method_spec array_data_rep.
Proof. reflexivity. Qed.

Remark set_lookup_array_type_remark:
   snd set_lookup_array_spec = set_lookup_method_spec array_data_rep.
Proof. reflexivity. Qed.

(** Based on these observations, we note that it wasn't necessary to define
    [set_insert_array_spec] so verbosely; we could have done this: *)

Definition set_insert_array_spec' : ident * funspec :=
   DECLARE _set_insert_array
   (set_insert_method_spec array_data_rep).

(** . . . and similarly for [set_lookup_array_spec, set_insert_list_spec, set_lookup_list_spec]. *)

(** Now we define [set_obj] in a way parameterized by the data representation: *)

Definition set_obj (instance: set_data_rep) (v: Z->bool) (obj: val) :=
  EX p: val, EX insert: val, EX lookup: val,
  !! is_pointer_or_null p &&
  func_ptr' (set_insert_method_spec instance) insert *
  func_ptr' (set_lookup_method_spec instance) lookup *
  data_at Ews set_t (p,(insert,lookup)) obj *
  instance v p.

(* ----------------------------------------------------------------- *)
(** *** funspec for the Create constructor  *)

(** Just as we made parametric funspecs for insert and lookup, we can make a
   parametric funspec for the set-creation functions, and then instantiate it for both array and list. *)
Definition create_spec (setrep: set_data_rep) : funspec :=
 WITH gv : globals
 PRE [ ]
   PROP ()
   PARAMS () GLOBALS(gv)
   SEP (mem_mgr gv)
 POST [ tptr set_t ]
  EX obj: val,
   PROP ()
   RETURN (obj)
   SEP (set_obj setrep (fun _ => false) obj; mem_mgr gv).

Definition set_create_array_spec : ident * funspec :=
 DECLARE _set_create_array
  (create_spec array_data_rep).

Definition set_create_list_spec : ident * funspec :=
 DECLARE _set_create_list
  (create_spec list_data_rep).

(* ================================================================= *)
(** ** Dependent funspecs, needed for specifying the wrapper functions *)

(** Now we can make a parametric funspec for the "convenience wrapper function" [set_insert],
   which performs a dynamic method lookup to call the function pointer in the [insert] field of the object.

  But something goes wrong . . . *)

Fail
Definition set_insert_spec :=
 DECLARE _set_insert
 WITH obj: val, f: Z -> bool, k: Z, gv: globals, setrep: set_data_rep
 PRE [ tptr set_t , tint ]
   PROP (0 <= k < N)
   PARAMS (obj;  Vint (Int.repr k)) GLOBALS(gv)
   SEP (set_obj setrep f obj; mem_mgr gv)
 POST [ tvoid ]
   PROP() RETURN()
   SEP (set_obj setrep (fun k' => orb (Z.eqb k' k) (f k')) obj; mem_mgr gv).
(* This indeed fails with the universe-inconsisency message:
  The term "(val * (Z -> bool) * Z * globals * set_data_rep)" has type
  "Type@{max(Set,block.u0,set_data_rep.u0)}"
 while it is expected to have type "Type@{NDmk_funspec.u0}" (universe inconsistency: Cannot enforce
 set_data_rep.u0 <= NDmk_funspec.u0 because
  NDmk_funspec.u0 <= rmaps.TypeTree.u0 < Maps.TREE.elements_correct.u0 <= set_data_rep.u0).
*)

(** What we tried to do here is put a [setrep] parameter in the WITH clause, so that the same
  [set_insert] function-call would work on any object in the class, even though different objects
  may have different internal data representations.  So, why did this cause a universe inconsistency?

  To explore this question, let's start with something simple in Rocq:
*)

Fail
Inductive t := A: (t -> nat) -> t.
(*  This indeed fails with the message,
   Non strictly positive occurrence of "t" in "(t -> nat) -> t". *)

Fail
Inductive t := A: forall (arg: t -> nat), t.
(** This fails with the same non-strictly-positive message, because it's just a desugaring of the same definition. *)

(**  In the Calculus of Inductive Constructions, one cannot do a contravariant quantification of this kind.
  In type theory this is called "contravariant" because if type [t2] contains more values than type [t1], then
  type [t2->nat] contains fewer functions than type [t1->nat].  For example, if [x] is in [t2] but not in [t1],
  and if the domain of function [f] contains all of [t1] but not [x], then [f: t1->nat] but NOT [f: t2->nat].
  Allowing contravariant inductive types would create paradoxes leading to inconsistency of the logic.
  The failure message "Non strictly positive occurrence" guards against such paradoxes.
  The Universe system of Rocq guards against other kinds of paradoxes: "types containing
    themselves."

   Let's examine the attempted [set_insert_spec] above.  The [WITH] clause behaves like a
   universal quantifier.  It's quantifying over [obj: val, f: Z -> bool, k: Z, gv: globals], which are all fine,
   but also over [setrep: set_data_rep], where [set_data_rep = (Z->bool)->val->mpred].
   That is, [set_insert_spec] is attempting to make an [mpred] that quantifies over an [mpred].
   This is an example of "impredicative quantification", which would cause paradoxes if permitted
    in Rocq, so it is ruled out by the Universe-checker.

   However, to reason about object-oriented programs (whether in C or C++ or Java or whatever language)
   we often need a kind of impredicative quantification.  The same is true for reasoning in functional
   programming languages (even if they are not officially "object-oriented") about function closures
   that use "abstract types as existential types."  Finally, the "this" or "self" parameter of an
   object-oriented method is a kind of contravariant quantification.  (The simple object-oriented
   pattern shown in this chapter does not demonstrate "self" parameters, however.)

  To support all these reasoning patterns, VST's program logic supports a form of impredicativity.
   (So also does the Iris program logic, which was inspired by VST's semantic model of impredicativity.)

   To use this advanced feature of VST to make a funspec whose [WITH] clause contains an [mpred],
   we must make a "dependent funspec".  You have seen funspecs of the form,
   form [DECLARE _ WITH _ ...]; these are "nondependent" funspecs, which are simpler.
   To make a dependent funspec, we proceed as follows:

Program Definition my_function_spec : ident * funspec :=
  DECLARE _my_function
  TYPE ...
  WITH ...
  PRE ...
  POST.
Next Obligation.
. . . proof of nonexpansiveness of precondition.
Qed.
Next Obligation.
. . . proof of nonexpansiveness of postcondition.
Qed.

  The new parts are: the [TYPE] and the proofs of nonexpansiveness.
  The [TYPE] is a reified description of the types of the [WITH] clause,
  organized so that VST can find where any [mpred]s are hiding inside.

  Nonexpansiveness is a technical property, explained in Chapter 15 of
   _Program Logics for Certified Compilers_ [Appel 2014] (in Bib.v).
  But we don't need to explain it here, because (when things go well) it is
  proved completely automatically by the [nonexpansive_prover] tactic.

  Let's do an example:
*)

Import rmaps.
Import compcert_rmaps.RML.R.

(** The WITH clause of [set_insert_spec] will look like this,
  - [WITH obj: val, f: Z -> bool, k: Z, gv: globals, setrep: set_data_rep]
 so the Type of the quantified tuple (obj,f,k,gv,setrep) will be
  - [val * (Z->bool) * Z * globals * set_data_rep]
 where [set_data_rep = (Z->bool)->val->mpred].

  To make a dependent funspec we need a semi-deep-embedded description
  of this type, using [TypeTree] constructors, like this: *)

Definition set_insert_withtype : TypeTree :=
            ProdType (ConstType (val * (Z->bool) * Z * globals))
                (ArrowType (ConstType (Z->bool))
                  (ArrowType (ConstType val)
                    Mpred)).

(* To demonstrate that this is indeed a reification of the desired type, we can
  "reflect" it: *)

Eval cbv [dependent_type_function_rec set_insert_withtype] in dependent_type_function_rec nil mpred
    set_insert_withtype.
(*   = (val * (Z -> bool) * Z * (positive -> val) * ((Z -> bool) -> val -> mpred))%type
     : Type
*)
(** We could instead have written, *)
Definition set_insert_withtype_alt : TypeTree :=
            ProdType (
                 ProdType (
                   ProdType (
                     ProdType (ConstType val)
                         (ArrowType (ConstType Z) (ConstType bool)))
                        (ConstType Z))
                       (ConstType globals))
                (ArrowType (ConstType (Z->bool))
                  (ArrowType (ConstType val)
                    Mpred)).

Eval cbv [dependent_type_function_rec set_insert_withtype_alt] in dependent_type_function_rec nil mpred
    set_insert_withtype_alt.

(** However, it is not necessary to reify the internal details of any component that contains no mpreds,
   and it's easier to write [ConstType (val * (Z->bool) * Z * globals)]. *)

(** We now use this reified type in the [TYPE] clause of a dependent funspec: *)

Program Definition set_insert_spec :=
 DECLARE _set_insert
 TYPE set_insert_withtype
 WITH obj: val, f: Z -> bool, k: Z, gv: globals, setrep: set_data_rep
 PRE [ tptr set_t , tint ]
   PROP (0 <= k < N)
   PARAMS (obj;  Vint (Int.repr k)) GLOBALS(gv)
   SEP (set_obj setrep f obj; mem_mgr gv)
 POST [ tvoid ]
   PROP() RETURN()
   SEP (set_obj setrep (fun k' => orb (Z.eqb k' k) (f k')) obj; mem_mgr gv).
(** What's left is two proof obligations, to prove the "nonexpansiveness" property
  of the precondition and postcondition (respectively).  This can be done using
 the [nonexpansive_prover]: *)
Next Obligation.
nonexpansive_prover.
unfold set_obj.
nonexpansive_prover.
Qed.
Next Obligation.
nonexpansive_prover.
unfold set_obj.
nonexpansive_prover.
Qed.

(** **** Exercise: 2 stars, standard (set_lookup_spec)

    This looks much like set_insert_spec, though the TYPE is very slightly different *)
Program Definition set_lookup_spec : ident * funspec
 (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** Funspecs for the client program *)

(** We demonstrate the use of "set" class with this simple client program,

int set_client(struct set *p) {
  set_insert(p,3);
  set_insert(p,5);
  set_insert(p,3);
  return set_lookup(p,1) + set_lookup(p,3);
}

 whose funspec looks like this:
*)

Program Definition set_client_spec :=
 DECLARE _set_client
 TYPE ProdType (ConstType (val * globals))
                (ArrowType (ConstType (Z->bool))
                  (ArrowType (ConstType val)
                    Mpred))
 WITH obj: val, gv: globals, setrep: set_data_rep
 PRE [ tptr set_t ]
   PROP ()
   PARAMS (obj) GLOBALS(gv)
   SEP (set_obj setrep (fun _ => false) obj; mem_mgr gv)
 POST [ tint ]
   PROP() RETURN (Vint (Int.repr 1)) SEP(mem_mgr gv; TT).
Next Obligation.
nonexpansive_prover.
unfold set_obj.
nonexpansive_prover.
Qed.
Next Obligation.
nonexpansive_prover.
Qed.

(** Here again is the [main] client function:

/* main function */
int main(void) {
  struct set *s1 = set_create_list();
  struct set *s2 = set_create_array();
  int n1 = set_client(s1);
  int n2 = set_client(s2);
  return n1-n2;
}

   The following specification of [main] looks trivial, but it's not!
    It claims that the client operating on array-sets returns the same value as
    the client operating on list-specs.  *)
Definition main_spec :=
  DECLARE _main
  WITH gv: globals
  PRE [ ]
    PROP ()  PARAMS () GLOBALS (gv) SEP(mem_mgr gv)
  POST [ tint ]
    PROP () RETURN(Vint Int.zero) SEP(TT).

(* ================================================================= *)
(** ** Proofs of the function bodies *)

(** As usual, we start by creating a [Gprog] list of funspecs. *)
Definition Gprog := [simple_malloc_spec;
                                  set_insert_array_spec; set_lookup_array_spec; set_create_array_spec;
                                  set_insert_list_spec; set_lookup_list_spec; set_create_list_spec;
                                  set_insert_spec; set_lookup_spec; set_client_spec;
                                  main_spec].

(** Now we leave most of the function-body proofs as exercises. *)

(** **** Exercise: 2 stars, standard (set_create_array_body) *)
Lemma set_create_array_body: semax_body Vprog Gprog f_set_create_array set_create_array_spec.
(** This proof is similar to set_create_array_body_warmup, above *)
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** Calling a function-pointer *)
Lemma set_insert_body: semax_body Vprog Gprog f_set_insert set_insert_spec.
Proof.
start_function.
unfold set_obj.
Intros p insert lookup.
forward.
assert_PROP (field_compatible set_t (DOT _objdata) obj) as Hobj by  entailer!.
(** Here, we call a function-pointer.  That is,
  - the LOCAL clause claims that temp-variable [_t'1] contains the value [insert],
  - the SEP clause claims that [insert] is a function-pointer whose funspec
     is [set_insert_method_spec setrep],
  - where [setrep] is an abstract predicate (see above the line!).
 In a typical case when calling a standard (extern global) function, [forward_call] finds
 the funspec by looking it up in [Delta_specs] (see above the line!).
 But when calling a function-pointer, we must find the funspec in a [func_ptr']
  resource in the SEP clause, as here. *)
forward_call (obj, f, k, p, gv). {
 (** Unfold and rewrite to separate the precondition-resource from the frame: *)
  unfold_data_at (data_at Ews set_t _ _).
  rewrite field_at_data_at'.
  simpl nested_field_type. simpl offset_val.
  rewrite isptr_offset_val_zero; auto with field_compatible.
  Intros.
  fold setrep_t.
  cancel.
}
(** After the call *)
Intros p'.
entailer!!.
unfold set_obj.
Exists p' insert lookup.
entailer!!.
unfold_data_at (data_at Ews set_t _ obj).
cancel.
rewrite field_at_data_at'.
simpl.
entailer!!.
Qed.

(** **** Exercise: 2 stars, standard (set_lookup_body) *)
Lemma set_lookup_body: semax_body Vprog Gprog f_set_lookup set_lookup_spec.
(** Hint: Much like set_insert_body. *)
(* FILL IN HERE *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** Proofs of the client functions *)

(** These are surprisingly easy! *)

(** **** Exercise: 1 star, standard (set_client_body) *)
Lemma set_client_body: semax_body Vprog Gprog f_set_client set_client_spec.
(** Hint: after you have defined [set_client_spec], this proof goes as follows:

Proof.
start_function.
fastforward.
cancel.
Qed.
*)
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (main_body) *)
Lemma main_body: semax_body Vprog Gprog f_main main_spec.
(** Hint: use fastforward *)
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** Conclusion

    This concludes the demonstration of how to verify an object-oriented program.
  The main points were:
 - Abstract representation predicates, permitting different instances to have different representations
 - Uniform specification interface, permitting one to verify a client program with respect to an abstract specification
 - Creating function-pointers and storing them into objects
 - Fetching function-pointers and calling them
 - Using dependent funspecs to handle the impredicative quantification caused by referring to one
   mpred (the hidden representation invariant) within another mpred (the funspec)

Development of this chapter was supported by National Science Foundation grant CCF-2219757
and by the Center for Prediction, Reasoning, and Intelligence for Multiphysics Exploration (C-PRIME),
a PSAAP-IV project funded by the Department of Energy, grant number DE-NA0004264.
*)

(* 2026-11-26 07:25 *)
