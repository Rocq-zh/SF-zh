(** * Verif_stack: 用链表实现的栈抽象数据类型 *)

(** 下面是一个 C 小程序 [stack.c]：

    #include <stddef.h>

    extern void * malloc (size_t n);
    extern void free (void *p);
    extern void exit(int n);

    struct cons {
      int value;
      struct cons *next;
    };

    struct stack {
      struct cons *top;
    };

    struct stack *newstack(void) {
      struct stack *p;
      p = (struct stack * ) malloc (sizeof (struct stack));
      if (!p) exit(1);
      p->top = NULL;
      return p;
    }

    void push (struct stack *p, int i) {
      struct cons *q;
      q = (struct cons * ) malloc (sizeof (struct cons));
      if (!q) exit(1);
      q->value = i;
      q->next = p->top;
      p->top = q;
    }

    int pop (struct stack *p) {
      struct cons *q;
      int i;
      q = p->top;
      p->top = q->next;
      i = q->value;
      free(q);
      return i;
    }

 该程序实现了一个栈【抽象数据类型|Abstract Data Type】（ADT）。
 - 创建新栈：[st = newstack();]
 - 将整数 [i] 压入栈：[push(st,i);]
 - 从栈中弹出：[i=pop(st);]

 该栈由一个头节点（[struct stack]）实现，
 指向由 cons 单元（[struct cons]）组成的链表。 *)

(* ================================================================= *)
(** ** 我们来验证吧！ *)

Require VC.Preface. (* 检查 VST 版本是否正确 *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import VC.stack.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.
Require Import VC.hints.  (* 导入本教程专用提示。 *)

(* ================================================================= *)
(** ** Malloc 与 free *)

(** 使用 C 的 malloc/free 库时，通过 [p=malloc(n);] 获取指向 [n] 字节内存块的指针 [p]；
  用完该内存块后，调用 [free(p)] 将其释放。
  [free] 函数如何知道要释放多少字节？

  答案是：malloc/free 库会在地址 [p] 之前放置一个额外的「头部」字段，
  实际得到的布局如下：

      +-----------+
      | header    |
      +-----------+
  p-->|  zero     |
      +-----------+
      |  one      |
      +-----------+
      |  two      |
      +-----------+

  本例中 [header=3]。

  在【分离逻辑|Separation Logic】中，我们可以将其描述为
  - [malloc_token Ews p * data_at Ews (Tstruct _mystruct noattr) (zero,one,two) p]
  其中 [malloc_token Ews p] 描述下图：

      +-----------+
      | header    |
      +-----------+
  p-->

  当然，malloc/free 库也可能采用其他方式「记住」[p] 所指向内存块的大小，
  因此它对 [malloc_token] 的表示【不一定】是偏移 -1 处的一个字。
  正因如此，malloc/free 库的【客户|Client】将 [malloc_token]
  视作一个【抽象谓词|Abstract Predicate】。
  malloc 与 free 的【函数规约|Function Specification】大致如下： *)

Definition malloc_spec_example  :=
 DECLARE _malloc
 WITH t:type, gv: globals
 PRE [ tuint ]
    PROP (0 <= sizeof t <= Int.max_unsigned;
          complete_legal_cosu_type t = true;
          natural_aligned natural_alignment t = true)
    PARAMS (Vint (Int.repr (sizeof t)))
    SEP (mem_mgr gv)
 POST [ tptr tvoid ] EX p:_,
    PROP ()
    RETURN (p)
    SEP (mem_mgr gv;
            if eq_dec p nullval then emp
            else (malloc_token Ews t p * data_at_ Ews t p)).

Definition free_spec_example :=
 DECLARE _free
 WITH t: type, p:val, gv: globals
 PRE [ tptr tvoid ]
     PROP ()
     PARAMS (p)
     SEP (mem_mgr gv; malloc_token Ews t p; data_at_ Ews t p)
 POST [ Tvoid ]
     PROP () RETURN () SEP (mem_mgr gv).

(** 若源程序调用 [malloc(sizeof(t))]，则 [forward_call]
    应当提供 C 类型 [t] 作为 WITH 见证。
    malloc 可能返回 NULL，此时后置条件的 SEP 部分为 [emp]；
    也可能返回一个指针，此时除了 [data_at_ Ews t p]，
    还会附带获得一个 [malloc_token Ews t p]。但切勿弄丢这个 [malloc_token]！
    稍后释放该对象时，需要将其传给 [free] 函数。

    SEP 谓词 [data_at_ Ews t p] 表示类型为 [t] 的【未初始化】结构体，
    它等价于 [data_at Ews t (default_val t) p]。
    [default_val] 基本上是一个填满 [Vundef] 值的结构体或数组。 *)

(* ================================================================= *)
(** ** 链表的规约

    这与 [Verif_reverse] 中的链表非常类似。 *)

Fixpoint listrep (il: list Z) (p: val) : mpred :=
 match il with
 | i::il' => EX y: val,
        malloc_token Ews (Tstruct _cons noattr) p *
        data_at Ews (Tstruct _cons noattr) (Vint (Int.repr i),y) p *
	listrep il' y
 | nil => !! (p = nullval) && emp
 end.

(** 对于用户定义的分离谓词，若像下面这样禁用自动简化，
  证明自动化的效果会更好： *)
Arguments listrep il p : simpl never.

(** 照例，我们应当填充 [saturate_local] 与 [valid_pointer] 提示数据库。 *)

(** **** 练习： 1 star，标准 (stack_listrep_properties) *)
Lemma listrep_local_prop: forall il p, listrep il p |--
        !! (is_pointer_or_null p  /\ (p=nullval <-> il=nil)).
(** 试着回想一下如何证明；也可以再翻看
  [Verif_reverse] 中的做法。 *)
(* 在这里填写 *) Admitted.
#[export] Hint Resolve listrep_local_prop : saturate_local.

Lemma listrep_valid_pointer:
  forall il p,
   listrep il p |-- valid_pointer p.
(** 试着回想一下如何证明；也可以再翻看
  [Verif_reverse] 中的做法。 *)
(* 在这里填写 *) Admitted.
#[export] Hint Resolve listrep_valid_pointer : valid_pointer.
(** [] *)

(* ================================================================= *)
(** ** 栈数据结构的规约 *)

(** 我们的栈数据结构如下所示：

      +-----------+
      | token     |
      +-----------+       +---------
  p-->|  top------+---q-->| linked list...
      +-----------+       +---------

 栈对象 [p] 指向一个头节点，该节点有一个字段 [top]
 （外加一个 malloc 令牌）；[top] 字段的【内容】
 是指向某链表的指针 [q]。 *)

Definition stack (il: list Z) (p: val) :=
 EX q: val,
  malloc_token Ews (Tstruct _stack noattr) p *
  data_at Ews (Tstruct _stack noattr) q p *
  listrep il q.

Arguments stack il p : simpl never.
(** **** 练习： 1 star，标准 (stack_properties) *)

Lemma stack_local_prop: forall il p, stack il p |--  !! (isptr p).
(* 在这里填写 *) Admitted.
#[export] Hint Resolve stack_local_prop : saturate_local.

Lemma stack_valid_pointer:
  forall il p,
   stack il p |-- valid_pointer p.
(* 在这里填写 *) Admitted.
#[export] Hint Resolve stack_valid_pointer : valid_pointer.
(** [] *)

(* ================================================================= *)
(** ** 栈操作的函数规约 *)

Definition newstack_spec : ident * funspec :=
 DECLARE _newstack
 WITH gv: globals
 PRE [ ]
    PROP () PARAMS() GLOBALS(gv) SEP (mem_mgr gv)
 POST [ tptr (Tstruct _stack noattr) ]
    EX p: val, PROP ( ) RETURN (p) SEP (stack nil p; mem_mgr gv).

Definition push_spec : ident * funspec :=
 DECLARE _push
 WITH p: val, i: Z, il: list Z, gv: globals
 PRE [ tptr (Tstruct _stack noattr), tint ]
    PROP (Int.min_signed <= i <= Int.max_signed)
    PARAMS (p; Vint (Int.repr i)) GLOBALS(gv)
    SEP (stack il p; mem_mgr gv)
 POST [ tvoid ]
    PROP ( ) RETURN () SEP (stack (i::il) p; mem_mgr gv).

Definition pop_spec : ident * funspec :=
 DECLARE _pop
 WITH p: val, i: Z, il: list Z, gv: globals
 PRE [ tptr (Tstruct _stack noattr) ]
    PROP ()
    PARAMS (p) GLOBALS(gv)
    SEP (stack (i::il) p; mem_mgr gv)
 POST [ tint ]
    PROP ( ) RETURN (Vint (Int.repr i)) SEP (stack il p; mem_mgr gv).

(** 将所有函数规约汇总如下： *)

Definition Gprog : funspecs :=
        ltac:(with_library prog [
                   newstack_spec; push_spec; pop_spec
 ]).

(* ================================================================= *)
(** ** 函数体的证明 *)

(** 【抽象数据类型】（ADT）是附带【表示|Representation】
  和一组【操作|Operation】的类型。
  ADT 的客户永远看不到其底层表示，只能调用这些操作；
  而操作的实现则需要直接操纵该表示。

  本例中 [stack] 就是我们的 ADT，操作为 [newstack]、[push] 与 [pop]。
  客户只能看到 [stack il p]，其中 [il] 是客户压入栈的值列表，
  [p] 是客户的「句柄」，即栈表示的地址。
  客户并不知道抽象列表 [il] 在 C 语言中
  是用单链表、双链表、数组还是其他数据结构表示的。
  客户【绝不展开】[stack] 的定义。

  [newstack, push, pop] 这些操作用 C 实现，
  （本例中）直接操纵一条单链表。
  证明其正确性需要了解内部表示。因此：

  提示：在 [body_pop]、[body_push] 与 [body_newstack] 的开头，
  首先应当执行 [unfold stack in *]。 *)

(** **** 练习： 2 stars，标准 (body_pop) *)
Lemma body_pop: semax_body Vprog Gprog f_pop pop_spec.
Proof.
start_function.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (body_push) *)
Lemma body_push: semax_body Vprog Gprog f_push push_spec.
Proof.
start_function.
forward_call (Tstruct _cons noattr, gv).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (body_newstack) *)
Lemma body_newstack: semax_body Vprog Gprog f_newstack newstack_spec.
Proof.
start_function.
(* 在这里填写 *) Admitted.
(** [] *)

(* 2026-12-06 15:12 *)
