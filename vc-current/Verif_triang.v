(** * Verif_triang: 栈函数的一个客户 *)

Require VC.Preface. (* 检查 VST 的正确版本 *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import VC.stack.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs.  mk_varspecs prog. Defined.

(** 这里有一些函数（在 [stack.c] 中），
  它们是栈【抽象数据类型|Abstract Data Type】的【客户|Client】。
  先把数 1,2,...,n 压入栈，再从栈中弹出这些数并求和。
  这样就计算出第 n 个【三角数|Triangular Number】，
  即 1+2+...+n = n(n+1)/2。

void push_increasing (struct stack *st, int n) {
  int i;
  i=0;
  while (i<n) {
     i++;
     push(st,i);
  }
}

int pop_and_add (struct stack *st, int n) {
  int i=0;
  int t, s=0;
  while (i<n) {
    t=pop(st);
    s += t;
    i++;
  }
  return s;
}

int main (void) {
  struct stack *st;
  int i,t,s;
  st = newstack();
  push_increasing(st, 10);
  s = pop_and_add(st, 10);
  return s;
}

 我们来验证这个程序吧！ *)

(* ================================================================= *)
(** ** 关于整数的证明 *)

(** 自然数的算术公理不太令人满意。
   例如，你可能以为 [a-b+b=a]，但事实并非如此： *)
Lemma nat_sub_add_yuck:
  ~ (forall a b: nat, a-b+b=a)%nat.
Proof.
intros.
intro.
specialize (H 0 1)%nat.
simpl in H. inversion H.
Qed.

(** 这恰好说明：如果负数并不存在，那也有必要把它们构造出来！
  在程序推理中，和许多其他数学分支一样，
  我们应当使用整数。在 Rocq 中该类型称为 [Z]。 *)
Lemma Z_sub_add_ok:
  forall a b : Z, a-b+b=a.
Proof. intros. lia. Qed.

(** [Z] 类型确实有一个归纳定义…… *)
Print Z.
(* Inductive Z : Set := Z0 : Z | Zpos : positive -> Z | Zneg : positive -> Z

    但我们通常更愿意对 [Z] 做【抽象】推理，
 使用 Rocq 库中的引理（由 Rocq 开发者
 从归纳定义证明而来）。
 从该归纳定义自动导出的 [Z] 归纳原理，
 通常并不是我们想用的那个！ *)

(** 考虑 [Z] 上的一个递归函数，它把 [5]
   变成列表 [5::4::3::2::1::nil]。
   在自然数中，这很容易定义： *)

Fixpoint decreasing_nat (n: nat) : list nat :=
 match n with S n' => n :: decreasing_nat n' | O => nil end.

(** 但在整数 [Z] 中，我们不能简单地对后继做模式匹配…… *)
Fail Fixpoint decreasing_Z (n: Z) : list Z :=
 match n with Z.succ n' => n :: decreasing_Z n' | 0 => nil end.
(** ……因为 [Z.succ] 是一个函数，而非构造子。 *)

(** 有两种方式可以定义一个产生递减 [Z] 列表的函数。
  首先，可以用 [Z.of_nat] 与 [Z.to_nat]： *)

Fixpoint decreasing_Z1_aux (n: nat) : list Z :=
  match n with
  | S n' => Z.of_nat n :: decreasing_Z1_aux n'
  | O => nil
  end.
Definition decreasing_Z1 (n: Z) : list Z :=
     decreasing_Z1_aux (Z.to_nat n).

(** 这可行，但做证明时频繁在 [Z] 与 [nat] 之间转换很别扭。
    我们想尽量留在整数中。于是还有另一种办法： *)

Check Z_gt_dec. (*   : forall x y : Z, {x > y} + {~ x > y} *)

Function decreasing (n: Z) {measure Z.to_nat n}:=
 if Z_gt_dec n 0 then n :: decreasing (n-1) else nil.
Proof.
(** 定义 [Function] 时必须提供一个 [measure]，
    即从参数类型（本例为 [Z]）到自然数的函数。
    还必须证明：函数体内每次递归调用都使该度量减小。
    本例只有一个递归调用，所以只有一条
    【证明义务|Proof Obligation】：表明若 [n>0] 则
    [Z.to_nat (n-1) < Z.to_nat n]。  *)
lia.
Defined.  (* 请用 [Defined] 而非 [Qed] 来结束你的 [Function]
 声明，这样 Rocq 才能在计算中使用你的函数。 *)

(** **** Exercise: 2 stars, standard (Zinduction)

    Rocq 对 [Z] 的标准归纳原理通常不是我们想要的，
    所以让我们定义一个更自然的归纳模式： *)
Lemma Zinduction: forall  (P: Z -> Prop),
  P 0 ->
  (forall i, 0 < i -> P (i-1) -> P i) ->
  forall n, 0 <= n -> P n.
Proof.
intros.
rewrite <- (Z2Nat.id n) in * by lia.
set (j := Z.to_nat n) in *. clearbody j.
Check inj_S.  (* 提示！这可能有用 *)
Print Z.succ.  (* 提示！[Z.succ(x)] 展开为 [x+1] *)
(* FILL IN HERE *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 关于第 n 个三角数的定理 *)

Definition add_list: list Z -> Z := fold_right Z.add 0.

(** **** Exercise: 2 stars, standard (add_list_decreasing) *)

(** 定理：列表 [(n)::(n-1):: ... :: 2::1] 的和是 [n*(n+1)/2]。 *)

Lemma add_list_decreasing_eq_alt: forall n,
  0 <= n ->
  (2 * (add_list (decreasing n)))%Z = (n * (n+1))%Z.
Proof.
  intros.
  pattern n; apply Zinduction.
  - reflexivity.
  - intros.
(** 警告！使用由 [Function] 定义的函数时，不要展开它们！
   临时去掉下一行的 (* 注释 *) 括号，看看会发生什么！ *)
(*  unfold decreasing. *)

(** 我们不展开 [decreasing]，而是使用 Rocq 为该 [Function]
   自动定义的等式。试试命令 [Search decreasing.]，
   看看 Rocq 为这个新 [Function] 定义了哪些推理原理。
   我们将用到这一个： *)
Check decreasing_equation.

    rewrite decreasing_equation.

(** 在本引理的证明中，你可能会发现 [ring_simplify]
    策略有用。可在 Rocq 参考手册中阅读相关内容。
    基本上，它接受含乘法与加法的公式并将其化简。
    但不用 [ring_simplify] 也行，只需用关于 [Z.add]
    与 [Z.mul] 的引理做普通改写。 *)
(* FILL IN HERE *) Admitted.

Lemma add_list_decreasing_eq: forall n,
  0 <= n ->
  add_list (decreasing n) = n * (n+1) / 2.
Proof.
  intros.
  apply Z.div_unique_exact.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 从 Verif_stack.v 复制来的定义

    我们在此重复 Verif_stack.v 中的一些内容。
   通常我们会把 .c 文件拆成单独的模块，
   并在各模块中做【可验证 C|Verifiable C】证明；
   本例则省去这些模块。
   直接跳到「Verif_stack.v 中重复内容到此结束」即可。 *)

(** 【分离逻辑|Separation Logic】中链表的规约 *)

Fixpoint listrep (il: list Z) (p: val) : mpred :=
 match il with
 | i::il' => EX y: val,
        malloc_token Ews (Tstruct _cons noattr) p *
        data_at Ews (Tstruct _cons noattr) (Vint (Int.repr i),y) p *
        listrep il' y
 | nil => !! (p = nullval) && emp
 end.

Lemma listrep_local_prop: forall il p, listrep il p |--
        !! (is_pointer_or_null p  /\ (p=nullval <-> il=nil)).
Proof.
induction il; intro; simpl.
unfold listrep.
entailer!. intuition.
unfold listrep; fold listrep.
Intros y.
entailer!.
split; intros. subst.
eapply field_compatible_nullval; eauto.
inversion H3.
Qed.
#[export] Hint Resolve listrep_local_prop : saturate_local.

Lemma listrep_valid_pointer:
  forall il p,
   listrep il p |-- valid_pointer p.
Proof.
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve listrep_valid_pointer : valid_pointer.

(** 栈数据结构的规约 *)

Definition stack (il: list Z) (p: val) :=
 EX q: val,
  malloc_token Ews (Tstruct _stack noattr) p *
  data_at Ews (Tstruct _stack noattr) q p * listrep il q.

Lemma stack_local_prop: forall il p, stack il p |--  !! (isptr p).
Proof.
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve stack_local_prop : saturate_local.

Lemma stack_valid_pointer:
  forall il p,
   stack il p |-- valid_pointer p.
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve stack_valid_pointer : valid_pointer.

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
    PROP ( ) RETURN() SEP (stack (i::il) p; mem_mgr gv).

Definition pop_spec : ident * funspec :=
 DECLARE _pop
 WITH p: val, i: Z, il: list Z, gv: globals
 PRE [ tptr (Tstruct _stack noattr) ]
    PROP ()
    PARAMS (p) GLOBALS(gv)
    SEP (stack (i::il) p; mem_mgr gv)
 POST [ tint ]
    PROP ( ) RETURN (Vint (Int.repr i)) SEP (stack il p; mem_mgr gv).

(** （Verif_stack.v 中重复内容到此结束） *)

(* ================================================================= *)
(** ** 栈客户函数的规约 *)

(** 花几分钟研究这些函数规约，并与 stack.c 的实现对照，
  直到你明白它们为何可能是恰当的
  【函数规约|Function Specification】。  *)

Definition push_increasing_spec :=
 DECLARE _push_increasing
 WITH st: val, n: Z, gv: globals
 PRE [ tptr (Tstruct _stack noattr), tint ]
   PROP (0 <= n <= Int.max_signed)
   PARAMS (st; Vint (Int.repr n)) GLOBALS(gv)
   SEP (stack nil st; mem_mgr gv)
 POST [ tvoid ]
   PROP() RETURN() SEP (stack (decreasing n) st; mem_mgr gv).

Definition pop_and_add_spec :=
 DECLARE _pop_and_add
 WITH st: val, il: list Z, gv: globals
 PRE [ tptr (Tstruct _stack noattr), tint ]
   PROP (Zlength il <= Int.max_signed;
         Forall (Z.le 0) il;
         add_list il <= Int.max_signed)
   PARAMS (st; Vint (Int.repr (Zlength il))) GLOBALS(gv)
   SEP (stack il st; mem_mgr gv)
 POST [ tint ]
   PROP()
   RETURN (Vint (Int.repr (add_list il)))
   SEP (stack nil st; mem_mgr gv).

Definition main_spec :=
 DECLARE _main
 WITH gv: globals
 PRE [ ] main_pre prog tt gv
 POST [ tint ]
   PROP( ) RETURN (Vint (Int.repr 55)) SEP( TT ).

(** 把所有函数规约放在一起 *)

Definition Gprog : funspecs :=
        ltac:(with_library prog [
                   newstack_spec; push_spec; pop_spec;
                   push_increasing_spec; pop_and_add_spec; main_spec
 ]).

(* ================================================================= *)
(** ** 栈客户函数体的证明 *)

(** **** Exercise: 3 stars, standard (body_push_increasing) *)
Lemma body_push_increasing: semax_body Vprog Gprog
                         f_push_increasing push_increasing_spec.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (add_list_lemmas) *)
Lemma add_list_app:
  forall al bl, add_list (al++bl) = add_list al + add_list bl.
(* FILL IN HERE *) Admitted.

Lemma add_list_nonneg:
 forall il,
  Forall (Z.le 0) il ->
  0 <= add_list il.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (add_list_sublist_bounds) *)
Lemma add_list_sublist_bounds:
 forall lo hi K il,
  0 <= lo <= hi ->
  hi <= Zlength il ->
  Forall (Z.le 0) il ->
  0 <= add_list il <= K ->
  0 <= add_list (sublist lo hi il) <= K.
Proof.
(** 提示：你不需要归纳。有用的引理有 [sublist_same、
  sublist_split、add_list_nonneg、add_list_app、Forall_sublist]，
  并用 [hint] 策略了解 [list_solve] 策略何时会有用。 *)
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (add_another)

    假设有一个整数列表 [il]，[il = [5;4;3;2;1]]，
   其中 [Znth 0 il = 5]、[Znth 4 il = 1]、[Zlength il = 5]，
   我们想把它们全加起来：5+4+3+2+1=15。
  假设已经加了前 [i] 个（比如取 [i=2]），
  即 5+4=9。现在要再加下一个，即第 [i] 个，
  也就是要计算 [9+3]。怎么知道这不会溢出
  C 有符号整数算术的范围？

  证明思路如下：列表中每个元素都非负；整个列表的和
  不超过 Int.max_signed；而非负列表的任何子列表之和
  都小于等于整表之和。 *)

Lemma add_another:
 forall il,
   Forall (Z.le 0) il ->
   add_list il <= Int.max_signed ->
  forall i : Z,
  0 <= i < Zlength il ->
  Int.min_signed <= Int.signed (Int.repr (add_list (sublist 0 i il))) +
           Int.signed (Int.repr (Znth i il)) <= Int.max_signed.
Proof.
intros.
assert (0 <= add_list il). {
  (* FILL IN HERE *) admit.
}
 assert (0 <= add_list (sublist 0 i il) <= Int.max_signed). {
  (* FILL IN HERE *) admit.
 }
 assert (H4: 0 <= add_list (sublist 0 (i+1) il) <= Int.max_signed). {
  (* FILL IN HERE *) admit.
 }
 assert (0 <= Znth i il <= Int.max_signed). {
  replace (Znth i il) with (add_list (sublist i (i+1) il)).
  -
   (* FILL IN HERE *) admit.
  -
   (* FILL IN HERE *) admit.
}

(**   接下来：[Int.signed (Int.repr (add_list (sublist 0 i il)))
      = add_list (sublist 0 i il)]。
   为此，我们将使用 [Int.signed_repr]： *)
Check Int.signed_repr.
(*   :   forall z : Z,   Int.min_signed <= z <= Int.max_signed ->
                     Int.signed (Int.repr z) = z. *)
rewrite Int.signed_repr by rep_lia.
(** [rep_lia] 就像 [lia]，但它还知道表示相关常量
    （如 Int.min_signed）的数值。 *)
rewrite Int.signed_repr by rep_lia.

rewrite (sublist_split 0 i (i+1)) in H4 by list_solve.
rewrite add_list_app in H4.
rewrite sublist_len_1 in H4 by list_solve.
simpl in H4.
rep_lia.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (body_pop_and_add) *)
Lemma body_pop_and_add: semax_body Vprog Gprog f_pop_and_add pop_and_add_spec.
Proof.
start_function.
forward.
forward.
forward_while (EX i:Z,
   PROP(0 <= i <= Zlength il)
   LOCAL (temp _st st;
          temp _i (Vint (Int.repr i));
          temp _n (Vint (Int.repr (Zlength il)));
         gvars gv)
   SEP (stack (sublist i (Zlength il) il) st; mem_mgr gv)).
+ (* 证明前置条件蕴含循环不变式 *)
(* FILL IN HERE *) admit.
+ (* 「检查表达式」：证明循环测试可求值 *)
entailer!.
+ (* 证明循环体保持循环不变式 *)
forward_call (st, Znth i il, sublist (i+1) (Zlength il) il, gv).
 (** 这个 [forward_call] 没能完全确定函数调用的【框架|Frame】。
   它无法把
   [stack (sublist i (Zlength il) il) st] 与

    stack (Znth i il :: sublist (i + 1) (Zlength il) il) st.

   匹配起来。需要你帮忙：用 [sublist_split、sublist_len_1]
   改写，证明

  sublist i (Zlength il) il = Znth i il :: sublist (i+1) (Zlength il) il.

   把目标改写成

   stack (Znth i il :: sublist (i + 1) (Zlength il) il) st
   |-- stack (Znth i il :: sublist (i + 1) (Zlength il) il) st * fold_right_sepcon Frame

   之后，只需做 [cancel]。  *)
(* FILL IN HERE *) admit.
(** 现在我们准备好对 C 语句 [ _s = _s + _t; ] 做 [forward] 了 *)
Fail forward.
(** 哎呀！我们无法对 [ _s = _s + _t; ] 做 [forward]，
    因为我们在【循环不变式|Loop Invariant】中忘了提到 [temp _s]！
    是时候从头再来了。

    顺带一提，走到语句 [ _s = _s + _t ] 时，
    [forward] 会要求你证明一个子目标，
    那里正可以用引理 [add_another]。 *)
Abort.

(** 把上面失败的证明粘贴进本引理，
   但要调整循环不变式：为 [_s] 添加一条 LOCAL 断言。 *)
Lemma body_pop_and_add: semax_body Vprog Gprog f_pop_and_add pop_and_add_spec.
Proof.
(** 提示：为 [temp _s ???] 选择循环不变式时，
    要设法让你能用上引理 add_another。 *)
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (body_main) *)
Lemma body_main: semax_body Vprog Gprog f_main main_spec.
Proof.
start_function.
(** 我们假定 [triang.c] 与某个 malloc/free 实现链接在一起。
    该假定由公理 [create_mem_mgr] 表达，
    可在这里用 [sep_apply] 引入它。
    另一方面，若要一个包含库的完整验证系统，
    就不该导入 [floyd.library]，
    而要实际链接一个 malloc/free 实现。
    但那超出了本章的范围。 *)
sep_apply (create_mem_mgr gv).
(** 你可以看到，这产生了 SEP 合取项 [mem_mgr gv]，
    它可用于满足 [newstack]、[push]、[pop] 等的前置条件。
    现在你可以完成这个证明了。  *)

(* FILL IN HERE *) Admitted.
(** [] *)

(* 2026-11-26 15:15 *)
