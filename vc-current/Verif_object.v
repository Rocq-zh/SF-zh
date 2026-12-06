(** * Verif_object: 如何验证面向对象程序 *)

(** 【面向对象|Object-Oriented】程序允许多个不同实现满足同一个接口。视编程语言而定，
  这些接口可能称为【类|Class】，而实现则可能是【实例|Instance】或【子类|Subclass】。
  【对象|Object】拥有【方法指针|Method Pointer】，指向各个 API 元素的实现；调用方法时，
  获取这些指针的过程称为【动态方法查找|Dynamic Method Lookup】。
  每个「对象」都有局部数据，称为【实例变量|Instance Variable】；同一类的不同实例之间，
  这些数据的类型可能不同，而由方法指针指向的方法实现知道如何解释该实例特有的表示。

  典型的基于类的语言将方法指针归入一张【方法表|Method Table】，
  但这只是一种优化，并非本质上必需。
  此外，Scheme、OCaml 和 Standard ML 等高阶函数式编程语言具有【函数闭包|Function Closure】：
  闭包包含一个「代码指针」（即单个方法指针）和一个「环境」（即实例变量）。
  也就是说，函数闭包本质上也是一类对象。

  在典型的面向对象语言中，这些机制都是语言内建的。
  C 语言没有内建对象系统，但你可以用结构体和函数指针「自造」一套对象系统。

  本章演示如何在 VST 中对一套用 C 自造的极简对象系统（包括其中的类、实例、
  方法指针与客户端程序）进行推理。同样的技术也可推广到更复杂的对象系统，
  例如带方法表和继承的系统。 *)

(**  标准前导部分。 *)
Require VC.Preface. (* 检查 VST 的正确版本 *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import VC.nonexpansive.  (* VST 2.17 之后无需导入此项 *)
Require Import VC.object.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.

(**  一个面向对象的 C 程序 *)

(** 这是 C 中一个非常简单的【面向对象|Object-Oriented】编程模式。C 【程序|Program】
  [object.c] 实现了「小整数集合」【类|Class】，以及该类的两个【实例|Instance】
  （一个基于链表，一个基于数组）和一个客户端程序。
  在此演示中，我们将所有组件放在同一个 .c 文件中；
  在更贴近实际的例子中，除了此处展示的面向对象技术外，还会结合 VSU 系统，
  验证按多个文件拆分的实现（下列各项各对应一个文件或模块）：
 - 类接口：类结构和抽象表示【类型|Type】，
       以及调用方法 [set_insert]、[set_lookup] 的便捷【函数|Function】。
 - 客户端函数 [set_client]，以指向该类中任意对象的指针为参数。
 - 类的实例 [list]，用链表实现面向对象接口。
 - 类的实例 [array]，用数组实现面向对象接口。
 - 主函数，分别创建这两种实例各一个，并对每个实例调用客户端函数。
 *)

(** 【类|Class】接口：类结构 [struct set]、抽象表示【类型|Type】 [struct setrep]，
  以及供客户端执行动态方法查找与调用的便捷【函数|Function】。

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

  客户端【函数|Function】示例。给定已创建的【实例|Instance】 [p]，
  依次插入元素 3、5，再幂等地插入 3，
  接着查找 1（返回 0）与 3（返回 1），最后返回二者之和（0+1=1）。

/* Example client function */
int set_client(struct set *p) {
  set_insert(p,3);
  set_insert(p,5);
  set_insert(p,3);
  return set_lookup(p,1) + set_lookup(p,3);
}

  一个用链表表示集合的类实例。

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

 一个用数组表示集合的类实例。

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

主函数：创建两个实例，分别运行客户端函数；由于二者应给出相同结果，最终返回 0。

/* main function */
int main(void) {
  struct set *s1 = set_create_list();
  struct set *s2 = set_create_array();
  int n1 = set_client(s1);
  int n2 = set_client(s2);
  return n1-n2;
}
*)

(**  辅助定义 *)

(** malloc 的函数规约是 [Verif_stack] 一章中所述规约的简化版本。 *)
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

(** 我们从一些便捷的定义开始： *)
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

(**  规约 *)

(* ################################################################# *)
(** * 不透明常量

    本程序管理小整数集合，即 [0 <= k < 100]。
    我们将 N=100 定义为「不透明常量」；详见参考手册 VC.pdf [Appel 2015a] (in Bib.v) 中的
    不透明常量一章，或参见 [Hashfun]。 *)
Definition N : Z := proj1_sig (opaque_constant 100).
Definition N_eq : N=100 := proj2_sig (opaque_constant _).
Hint Rewrite N_eq : rep_lia.

(** 为什么不直接写 [Definition N := 100.] ？
  因为验证中经常会用到 [Zrepeat Vundef N] 这类项，若对其使用 [simpl]，
  便会将其展开为一长串 [Vundef]，极大地拖慢速度。
  「不透明常量」这一技巧正是为了避免不必要的展开，同时仍允许 [rep_lia] 策略访问该值。 *)

(* ################################################################# *)
(** * 数组表示的函数模型

    该 C 程序包含「set」【类|Class】的两个【实例|Instance】，二者均关联到同一个
  函数模型，即标准集合论中的 [Z->bool]。

  「array」实例用 100 字节的数组表示小整数集合：第 [i] 个字节非零，
  当且仅当 [i] 属于该集合。

  由于 [data_at] 对数组的标准函数模型是 [val] 列表，我们定义 [eval_array]
  来关联 [Z->bool] 与 [list val]。 *)

Fixpoint eval_array (i: Z) (n: nat) (f: Z -> bool) : list val :=
 match n with O => nil | (S n') => Val.of_bool (f i) :: eval_array (i+1) n' f end.

(** 以下是关于 [eval_array] 的几条实用引理： *)

(** **** 练习： 2 stars，标准 (update_eval_array) *)
Lemma update_eval_array: forall n f k,
 0 <= k < Z.of_nat n ->
 upd_Znth k (eval_array 0 n f) (Val.of_bool true) =
 eval_array 0 n (fun k' => orb (k' =? k) (f k')).
(** 这一引理虽非完全平凡，但证明思路直截了当。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (Znth_eval_array) *)
Lemma Znth_eval_array: forall n f k,
  0 <= k < Z.of_nat n ->  Znth k (eval_array 0 n f) = Val.of_bool (f k).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (eval_array_emptyset) *)
Lemma eval_array_emptyset: forall n,
 0 <= n ->
eval_array 0 (Z.to_nat n) (fun _ : Z => false) = Zrepeat Vfalse n.
(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 表示关系: array_data_rep *)

(** 与往常一样，我们用一个称为「表示关系」的内存谓词（mpred），将 C 数据结构关联到其函数模型。 *)

Definition array_data_rep (v: Z->bool) (p: val) : mpred :=
  data_at Ews setrep_array_t (eval_array 0 (Z.to_nat N) v) p.

(* ================================================================= *)
(** ** 用链表表示集合 *)

(** 我们从链表常用的【分离逻辑|Separation Logic】【谓词|Predicate】开始。 *)
Fixpoint listrep (il: list Z) (p: val) : mpred :=
 match il with
 | i::il' => EX y: val,
        data_at Ews setrep_list_t (Vint (Int.repr i),y) p *
	listrep il' y
 | nil => !! (p = nullval) && emp
 end.

(** 与往常一样，如下所示禁用自动简化后，用户自定义分离谓词的证明自动化效果会更好： *)
Arguments listrep il p : simpl never.

(** 与往常一样，我们应向提示数据库 [saturate_local] 和 [valid_pointer] 添加相应引理。 *)

(** **** 练习： 1 star，标准 (set_listrep_properties)

    看看你是否还记得如何证明这些引理，或重温 [Verif_reverse] 以了解具体做法。 *)
Lemma listrep_local_prop: forall il p, listrep il p |--
        !! (is_pointer_or_null p  /\ (p=nullval <-> il=nil)).
(* 在这里填写 *) Admitted.
#[export] Hint Resolve listrep_local_prop : saturate_local.

Lemma listrep_valid_pointer:
  forall il p,
   listrep il p |-- valid_pointer p.
(* 在这里填写 *) Admitted.
#[export] Hint Resolve listrep_valid_pointer : valid_pointer.
(** [] *)

(* ################################################################# *)
(** * 表示关系: list_data_rep *)

Definition list_data_rep (f: Z -> bool) (p: val) :=
  EX al: list Z,
   !! (Forall (fun i => 0 <= i < N) al /\ forall i, f i = true <-> In i al) &&
  listrep al p.

(* ################################################################# *)
(** * array_data_rep 与 list_data_rep 具有相同的 Rocq 类型，这是有意为之 *)

(**  我们特意确保 list_data_rep 与 array_data_rep 的【类型签名|Type Signature】相同。
  这将使我们之后能够进行泛化。 *)
Remark data_rep_types:
   ltac:(match type of list_data_rep with ?t => exact t end) =
   ltac:(match type of array_data_rep with ?t => exact t end).
Proof. reflexivity. Qed.

(* ================================================================= *)
(* ** 函数规约 *)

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

(** 看看数组与链表的「insert」【函数规约|Funspec】何其相似：
  只要 [array_data_rep] 与 [list_data_rep] 相等（当然事实并非如此！），
  二者就会完全一致。 *)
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

(** 你可能已经注意到，C 函数 [set_insert_list] 调用了 [malloc]，
  因此函数规约 [set_insert_list_spec] 需要 [mem_mgr gv] 和 [GLOBALS(gv)]。
  [set_insert_array] 并未调用 [malloc]，人们或许以为其函数规约无需这两项；
  但为了保持两个函数规约的结构一致，我们在 [set_insert_array_spec] 中特意加入了这些依赖。 *)

(** **** 练习： 1 star，标准 (set_insert_array_body) *)
Lemma set_insert_array_body: forall Gprog, semax_body Vprog Gprog f_set_insert_array set_insert_array_spec.
Proof.
intros.
start_function.
unfold array_data_rep.
assert_PROP (isptr p) by entailer!.
rewrite (data_at_tptr_whatever Ews setrep_t setrep_array_t) by auto.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (set_lookup_array_body) *)
Lemma set_lookup_array_body: forall Gprog, semax_body Vprog Gprog f_set_lookup_array set_lookup_array_spec.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (set_insert_list_body) *)
Lemma set_insert_list_body: semax_body Vprog [simple_malloc_spec] f_set_insert_list set_insert_list_spec.
Proof.
intros.
start_function.
unfold list_data_rep.
Intros al.
assert_PROP (is_pointer_or_null p) by entailer!.
rewrite (data_at_tptr_whatever Ews setrep_t setrep_list_t) by auto.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (set_lookup_list_body) *)
Lemma set_lookup_list_body: forall Gprog, semax_body Vprog Gprog f_set_lookup_list set_lookup_list_spec.
(* 在这里填写 *) Admitted.
(** [] *)

(**  热身：几乎是面向对象的，缺少表示谓词的参数化 *)

Module Not_General_Enough.
(** 作为热身练习，在证明完全通用的面向对象版本之前，
  我们先针对数组表示这一特例，用函数指针完成证明。
  [set] 类的实例由一个占 3 个字的结构体表示，内含一个数据指针和两个方法指针。
  若只存在数组这一种实例，我们可以这样写： *)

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

(* ################################################################# *)
(** *  现在证明这个不完全面向对象的版本。 *)

(** **** 练习： 2 stars，标准 (set_create_array_body_warmup) *)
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
(* 在这里填写 *) admit.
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
(* 在这里填写 *) Admitted.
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

(** **** 练习： 2 stars，标准 (set_lookup_body_warmup) *)
Lemma set_lookup_body: semax_body Vprog Gprog f_set_lookup set_lookup_spec.
(* 在这里填写 *) Admitted.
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

(* ################################################################# *)
(** * 现在我们遇到了问题。

    正如前文所述，这种方法不够通用：[set_obj] 的定义不允许 [array_data_rep] 以外的任何表示。
  例如，若尝试证明 [set_create_list]，便会寸步难行。 *)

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
(** 到这里我们走进了死胡同。
  - 函数规约不匹配，即 [snd set_insert_list_spec <> snd set_insert_array_spec]
  - 数据表示不匹配，即 [list_data_rep <> array_data_rep]
 因此，我们需要一个更通用的 [set_obj] 定义。
 *)
Abort.

End Not_General_Enough.

(**  用抽象的 data_rep 谓词对 obj_rep 进行参数化 *)

(** 解决这一问题的办法，是以描述内部（特定于实例的）数据表示的谓词作为参数，
  对 [set_obj] 进行参数化。我们将这类数据表示谓词的类型定义为： *)

Definition set_data_rep : Type := (Z -> bool) -> val -> mpred.

Check array_data_rep : set_data_rep.
Check list_data_rep : set_data_rep.

(** 现在，我们将之前 [set_insert_array_spec] 与 [set_insert_list_spec] 中的集合数据表示提取出来： *)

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

(**  对于 lookup 方法同样如此： *)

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

(** 现在我们可以给出比上方注记 [insert_specs_similar] 更有用的陈述：
  后者形如 [False -> ...]，终究是空洞成立的。 *)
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

(** 由此可见，原本不必将 [set_insert_array_spec] 写得那样冗长，直接这样定义即可： *)

Definition set_insert_array_spec' : ident * funspec :=
   DECLARE _set_insert_array
   (set_insert_method_spec array_data_rep).

(** [set_lookup_array_spec, set_insert_list_spec, set_lookup_list_spec] 亦然。 *)

(** 现在，我们以数据表示为参数来定义 [set_obj]： *)

Definition set_obj (instance: set_data_rep) (v: Z->bool) (obj: val) :=
  EX p: val, EX insert: val, EX lookup: val,
  !! is_pointer_or_null p &&
  func_ptr' (set_insert_method_spec instance) insert *
  func_ptr' (set_lookup_method_spec instance) lookup *
  data_at Ews set_t (p,(insert,lookup)) obj *
  instance v p.

(* ----------------------------------------------------------------- *)
(** *** Create 构造子的函数规约 *)

(** 正如我们为 insert 和 lookup 构造了【参数化|Parametric】【函数规约|Funspec】，
  我们也可以为集合创建函数构造参数化的函数规约，再分别针对数组与链表加以实例化。 *)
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

(**  用于规约包装函数的依赖函数规约 *)

(** 现在我们可以为「便捷包装函数」[set_insert] 构造参数化的【函数规约|Funspec】，
  该函数通过动态方法查找调用对象 [insert] 字段中的【函数指针|Function Pointer】。

  但出了点问题…… *)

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
(* 这确实会因宇宙不一致而报错：
  项 "(val * (Z -> bool) * Z * globals * set_data_rep)" 的类型是
  "Type@{max(Set,block.u0,set_data_rep.u0)}"
  而期望类型是 "Type@{NDmk_funspec.u0}"（宇宙不一致：无法强制
  set_data_rep.u0 <= NDmk_funspec.u0，因为
  NDmk_funspec.u0 <= rmaps.TypeTree.u0 < Maps.TREE.elements_correct.u0 <= set_data_rep.u0）。
*)

(** 我们在这里尝试在 WITH 子句中加入 [setrep] 参数，使同一个 [set_insert] 调用
  能作用于该类的任意对象，即便不同对象的内部数据表示各异。那么，为什么这会导致
  宇宙不一致（universe inconsistency）？

  为探讨这一问题，我们先看 Rocq 中一个简单的例子：
 *)

Fail
Inductive t := A: (t -> nat) -> t.
(* 这确实会报如下错误：
   "t" 在 "(t -> nat) -> t" 中的出现不是严格正的。 *)

Fail
Inductive t := A: forall (arg: t -> nat), t.
(** 这同样会因非严格正性错误而失败，因为它只是同一定义的脱糖形式。 *)

(** 在【归纳构造演算|Calculus of Inductive Constructions】中，无法进行这种形式的逆变量化。
  在类型理论中，这称为「逆变」（contravariant），因为若类型 [t2] 包含的值比类型 [t1] 多，
  则类型 [t2->nat] 包含的函数比类型 [t1->nat] 少。例如，若 [x] 属于 [t2] 而不属于 [t1]，
  且函数 [f] 的定义域覆盖整个 [t1] 却不含 [x]，则 [f: t1->nat]，但并非 [f: t2->nat]。
  允许逆变归纳类型会引发悖论，导致逻辑不一致。
  错误信息「Non strictly positive occurrence」正是为了防范这类悖论。
  Rocq 的宇宙（Universe）系统则用于防范另一类悖论：「包含自身的类型」。

  让我们考察上面尝试定义的 [set_insert_spec]。[WITH] 子句的作用类似于全称量词。
  它对 [obj: val, f: Z -> bool, k: Z, gv: globals] 进行量化，这些都没有问题；
  但它还对 [setrep: set_data_rep] 进行了量化，其中 [set_data_rep = (Z->bool)->val->mpred]。
  也就是说，[set_insert_spec] 试图构造一个对 [mpred] 进行量化的 [mpred]。
  这属于「非直谓量化」（impredicative quantification）；若在 Rocq 中允许这种量化，
  便会产生悖论，因此会被宇宙检查器拒绝。

  然而，要推理面向对象程序（无论采用 C、C++、Java 还是其他语言），
  我们往往需要某种形式的非直谓量化。在函数式编程语言中（即便它们并非正式的「面向对象」语言），
  对那些「将抽象类型视为存在类型」的函数闭包进行推理时同样如此。
  此外，面向对象方法的「this」或「self」参数也是一种逆变量化
  （不过本章展示的简单面向对象模式并未涉及「self」参数）。

  为支持这些推理模式，VST 的程序逻辑引入了一种非直谓性
  （Iris 程序逻辑亦是如此，其灵感正源自 VST 关于非直谓性的语义模型）。

  要借助 VST 的这一高级特性，在 [WITH] 子句中包含 [mpred]，
  我们必须构造「依赖函数规约」（dependent funspec）。
  此前见过的形如 [DECLARE _ WITH _ ...] 的函数规约较为简单，属于「非依赖」函数规约。
  构造依赖函数规约的步骤如下：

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

  新增的部分是 [TYPE] 子句以及【非扩张性|Nonexpansiveness】证明。
  [TYPE] 是 [WITH] 子句中各类型的【重化|Reified】描述，
  其结构能让 VST 找出其中隐藏的所有 [mpred]。

  非扩张性是一项技术性质，详见 _Program Logics for Certified Compilers_ [Appel 2014] (in Bib.v)
  第 15 章。此处无需详述，因为（在一切顺利时）[nonexpansive_prover] 策略
  可以完全自动地完成证明。

  来看一个例子：
 *)

Import rmaps.
Import compcert_rmaps.RML.R.

(** [set_insert_spec] 的 WITH 子句如下：
  - [WITH obj: val, f: Z -> bool, k: Z, gv: globals, setrep: set_data_rep]
 因此，被量化元组 (obj,f,k,gv,setrep) 的类型为
  - [val * (Z->bool) * Z * globals * set_data_rep]
 其中 [set_data_rep = (Z->bool)->val->mpred]。

  为了构造依赖【函数规约|Funspec】，我们需要借助 [TypeTree] 构造子，
  给出该类型的半深嵌入描述，如下所示： *)

Definition set_insert_withtype : TypeTree :=
            ProdType (ConstType (val * (Z->bool) * Z * globals))
                (ArrowType (ConstType (Z->bool))
                  (ArrowType (ConstType val)
                    Mpred)).

(* 为表明这确实是对所需类型的重化，我们可以将其「反映」出来： *)

Eval cbv [dependent_type_function_rec set_insert_withtype] in dependent_type_function_rec nil mpred
    set_insert_withtype.
(*   = (val * (Z -> bool) * Z * (positive -> val) * ((Z -> bool) -> val -> mpred))%type
     : Type
*)
(** 我们也可以改写为： *)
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

(** 不过，对于不含 [mpred] 的部分，无需重化其内部细节，
  直接写成 [ConstType (val * (Z->bool) * Z * globals)] 更为简便。 *)

(** 现在，我们将这一重化类型填入依赖【函数规约|Funspec】的 [TYPE] 子句： *)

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
(** 余下两个证明义务，分别用于证明【前置条件|Precondition】与【后置条件|Postcondition】的
  【非扩张性|Nonexpansiveness】，可借助 [nonexpansive_prover] 完成： *)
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

(** **** 练习： 2 stars，标准 (set_lookup_spec)

    它与 set_insert_spec 非常相似，只是 TYPE 略有不同。 *)
Program Definition set_lookup_spec : ident * funspec
 (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(* ################################################################# *)
(** * 客户端程序的函数规约 *)

(** 我们用下面这个简单的客户端程序演示「set」类的用法：

int set_client(struct set *p) {
  set_insert(p,3);
  set_insert(p,5);
  set_insert(p,3);
  return set_lookup(p,1) + set_lookup(p,3);
}

 其函数规约如下：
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

(** 这里再次给出 [main] 客户端函数：

/* main function */
int main(void) {
  struct set *s1 = set_create_list();
  struct set *s2 = set_create_array();
  int n1 = set_client(s1);
  int n2 = set_client(s2);
  return n1-n2;
}

   下面这个 [main] 的规约看似微不足道，实则不然！
   它断言：操作数组集合的客户端与操作链表集合的客户端返回相同的值。 *)
Definition main_spec :=
  DECLARE _main
  WITH gv: globals
  PRE [ ]
    PROP ()  PARAMS () GLOBALS (gv) SEP(mem_mgr gv)
  POST [ tint ]
    PROP () RETURN(Vint Int.zero) SEP(TT).

(**  函数体的证明 *)

(** 与往常一样，我们先创建函数规约列表 [Gprog]。 *)
Definition Gprog := [simple_malloc_spec;
                                  set_insert_array_spec; set_lookup_array_spec; set_create_array_spec;
                                  set_insert_list_spec; set_lookup_list_spec; set_create_list_spec;
                                  set_insert_spec; set_lookup_spec; set_client_spec;
                                  main_spec].

(** 现在我们将函数体的大部分证明留作练习。 *)

(** **** 练习： 2 stars，标准 (set_create_array_body) *)
Lemma set_create_array_body: semax_body Vprog Gprog f_set_create_array set_create_array_spec.
(** 该证明与上面的 set_create_array_body_warmup 类似。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(**  调用函数指针 *)
Lemma set_insert_body: semax_body Vprog Gprog f_set_insert set_insert_spec.
Proof.
start_function.
unfold set_obj.
Intros p insert lookup.
forward.
assert_PROP (field_compatible set_t (DOT _objdata) obj) as Hobj by  entailer!.
(** 在这里，我们调用的是一个函数指针。也就是说，
  - LOCAL 子句断言临时变量 [_t'1] 的值为 [insert]，
  - SEP 子句断言 [insert] 是函数指针，其函数规约
    为 [set_insert_method_spec setrep]，
  - 其中 [setrep] 是抽象谓词（见横线上方！）。
  在调用标准（extern 全局）函数的典型情形中，[forward_call]
  会在 [Delta_specs] 中查找函数规约（见横线上方！）。
  但调用函数指针时，我们必须像这里这样，从 SEP 子句的 [func_ptr']
  资源中提取该函数规约。 *)
forward_call (obj, f, k, p, gv). {
 (** 展开并改写，将前置条件资源与框架分离： *)
  unfold_data_at (data_at Ews set_t _ _).
  rewrite field_at_data_at'.
  simpl nested_field_type. simpl offset_val.
  rewrite isptr_offset_val_zero; auto with field_compatible.
  Intros.
  fold setrep_t.
  cancel.
}
(** 调用之后 *)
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

(** **** 练习： 2 stars，标准 (set_lookup_body) *)
Lemma set_lookup_body: semax_body Vprog Gprog f_set_lookup set_lookup_spec.
(** 提示：与 set_insert_body 非常类似。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 客户端函数的证明 *)

(** 这些证明出乎意料地简单！ *)

(** **** 练习： 1 star，标准 (set_client_body) *)
Lemma set_client_body: semax_body Vprog Gprog f_set_client set_client_spec.
(** 提示：定义 [set_client_spec] 之后，该证明如下：

Proof.
start_function.
fastforward.
cancel.
Qed.
*)
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (main_body) *)
Lemma main_body: semax_body Vprog Gprog f_main main_spec.
(** 提示：使用 fastforward *)
(* 在这里填写 *) Admitted.
(**
 *)

(**  结论

    至此，我们完成了对面向对象程序验证的演示。
  要点如下：
 - 抽象表示谓词，使不同实例可采用不同的数据表示；
 - 统一的规约接口，使客户端程序可针对抽象规约进行验证；
 - 创建函数指针并将其存入对象；
 - 取出函数指针并加以调用；
 - 使用依赖函数规约，以处理在一个 mpred（函数规约）内部引用另一个
   mpred（隐藏的表示不变式）所带来的非直谓量化。

本章的开发得到美国国家科学基金会拨款 CCF-2219757 以及多物理场探索预测、
推理与智能中心（C-PRIME）的支持；该中心为美国能源部资助的 PSAAP-IV 项目，
拨款编号 DE-NA0004264。
 *)

(* 2026-12-06 15:12 *)
