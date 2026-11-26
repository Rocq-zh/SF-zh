(** * Verif_append2: 魔杖与部分数据结构 *)

(* ================================================================= *)
(** ** 分离蕴含 *)

(** 【分离蕴含|Separating Implication】是另一种
  【分离逻辑|Separation Logic】运算符。
  在【可验证 C|Verifiable C】中它写作 [-*]。
  由于其形状，它通常被称作【魔杖|Magic Wand】。
 下面的 [Locate] 命令与 [Check] 命令
 显示该记号定义及其定型信息。 *)

Require VC.Preface. (* 检查 VST 的正确版本 *)

Require Import VST.floyd.proofauto.

Locate "-*".
   (* Notation "P '-*' Q" := wand P Q : logic (default interpretation) *)
Check wand. (* : mpred -> mpred -> mpred *)

(** 在分离逻辑中，【堆片|Heaplet】（一片内存）[m] 满足 [P -* Q]
  当且仅当：对任意可能的堆片 [n]，若 [n] 与 [m] 不相交，
  且 [n] 满足 [P]，则 [n] 与 [m] 的组合将满足 [Q]。

  分离蕴含最重要的证明规则是【伴随性质|Adjoint Property】。
  它说，[P*Q] 蕴含 [R] 当且仅当 [P] 蕴含 [Q-*R]。
  这条规则在可验证 C 中称为 [wand_sepcon_adjoint]。 *)

Check wand_sepcon_adjoint.
  (* : forall P Q R : mpred, P * Q |-- R   <->   P |-- Q -* R *)

(** 由于这一性质，我们也把 [-*] 叫作 [*] 的【右伴随|Right Adjoint】。
  在命题逻辑中，蕴含 [->] 是合取 [/\] 的右伴随。 *)

Lemma implies_and_adjoint:
   forall P Q R : Prop, (P /\ Q -> R)  <->  (P -> (Q -> R)).
Proof. intuition. Qed.

(** 这一内在相似性给了 [-*] 「分离蕴含」这个名字。
  下面是 [-*] 的另外两条重要性质；我们可以轻易找到
  命题逻辑「蕴含」的对应物。 *)

(** 分离蕴含的证明规则： *)

Check wand_derives.
  (* : forall P P' Q Q' : mpred,
       P' |-- P -> Q |-- Q' -> P -* Q |-- P' -* Q' *)

Check modus_ponens_wand.
  (*   : forall P Q : mpred, P * (P -* Q) |-- Q  *)

(** 现在，我们学习用伴随性质来证明关于 [-*] 的
  其他分离逻辑规则。先从一条简单的开始。 *)

Lemma wand_trivial: forall P Q: mpred, P |-- Q -* (P * Q).
Proof.
  intros.
  rewrite <- wand_sepcon_adjoint.
  apply derives_refl.
Qed.

(** 接着，我们将从伴随性质重新证明 [-*] 与 [*] 的
  假言推理规则。 *)

Lemma modus_ponens_wand_from_adjoint: forall P Q : mpred, P * (P -* Q) |-- Q.
Proof.
  intros.
  rewrite sepcon_comm.
  rewrite -> wand_sepcon_adjoint.
  apply derives_refl.
Qed.

(** 现在用 [wand_sepcon_adjoint] 与 [modus_ponens_wand]
  证明 [wand_derives]。你可以使用关于 [*] 的其他证明规则，
  如 [sepcon_derives]。另外，策略 [sep_apply] 可能有用。 *)

(** **** Exercise: 2 stars, standard: (wand_derives) *)
Lemma wand_derives_from_adjoint_and_modus_ponens:
  forall P P' Q Q' : mpred,
   P' |-- P  ->  Q |-- Q'  ->  P -* Q |-- P' -* Q'.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** 定理 [wand_frame_ver] 是蕴含【传递性|Transitivity】的对应物。
  正如我们将看到的，它允许魔杖【框架|Frame】的「纵向组合」。  *)

Check wand_frame_ver.
  (*   : forall P Q R : mpred, (P -* Q) * (Q -* R) |-- P -* R  *)

(** 用 [wand_sepcon_adjoint] 与 [sep_apply (modus_ponens_wand ...)] 证明它 *)

(** **** Exercise: 2 stars, standard: (wand_frame_ver) *)
Lemma wand_frame_ver_from_adjoint_and_modus_ponens:
  forall P Q R : mpred, (P -* Q) * (Q -* R) |-- P -* R.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** 更多练习：证明 [emp -* emp] 与 [emp] 等价。 *)

(** **** Exercise: 3 stars, standard: (emp_wand_emp) *)
Lemma emp_wand_emp_right: emp |-- emp -* emp.
Proof.
(* FILL IN HERE *) Admitted.

Lemma emp_wand_emp_left: emp -* emp |-- emp.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 用魔杖表示列表段 *)

Require Import VC.append.
Require Import VC.Verif_append1.

(** 在 [Verif_append1] 中，我们递归定义了一条新的
  分离逻辑谓词：【列表段|List Segment】。该谓词描述
  一个包含部分链表的堆片。

  本章学习描述部分数据结构的另一种方式：
  我们把魔杖与量词结合使用。

  这是一个自然的想法。以链表为例，把一条链表
  接到部分链表（或列表段）的尾部，会得到一条
  从头起完整的链表。因此，部分链表可以用
  「所添加的列表 -* 完整列表」来描述。形式化地： *)

Definition wlseg (contents: list val) (x y: val) : mpred :=
  ALL tail: list val, listrep tail y -* listrep (contents ++ tail) x.

(** 这里 [wlseg] 中的 w 代表「魔杖」（wand）。

   这个定义与 [lseg] 非常不同，却简洁而优美。
   它还能很好地推广到树等其他数据结构。

   让我们证明 [wlseg] 的一些基本性质。下列引理
   表明如何引入魔杖表达式（[emp_wlseg] 与
   [singleton_wlseg]）、如何消去魔杖表达式（[wlseg_list]）
   以及如何合并两条魔杖表达式（[wlseg_wlseg]）。

   这个定义中有两个逻辑运算符：[-*] 与
   【全称量词|Universal Quantifier】。此前我们已经学过
   如何证明关于 [*] 与 [-*] 的性质。要证明关于全称量词的
   性质，我们将使用 [allp_left] 与 [allp_right]。 *)

Check allp_left.
  (*  : forall (P : ?B -> mpred) (x : ?B) (Q : mpred),
       P x |-- Q -> ALL x : _ , P x |-- Q   *)
Check allp_right.
  (*  : forall (P : mpred) (Q : ?B -> mpred),
       (forall v : ?B, P |-- Q v) -> P |-- ALL x : _ , Q x  *)

(** [wlseg] 的第一条性质是我们可以从 [emp]
   引入 [wlseg]。 *)

Lemma emp_wlseg: forall (x: val),
  emp |-- wlseg [] x x.
Proof.
  intros.
  unfold wlseg.
  apply allp_right; intro tail.
  rewrite <- wand_sepcon_adjoint.
  rewrite emp_sepcon.
  simpl app.
  apply derives_refl.
Qed.

(** 接下来，我们表明两条 [wlseg] 谓词可以合并为一条。 *)

Lemma wlseg_wlseg: forall (s1 s2: list val) (x y z: val),
  wlseg s2 y z * wlseg s1 x y |-- wlseg (s1 ++ s2) x z.
Proof.
 intros.
 unfold wlseg.
 (** 首先，提取右侧全称量化的变量 [tail]。 *)
 apply allp_right; intro tail.
 (** 接着，用 [tail] 实例化左侧第一个量化的 [tail0]。 *)
 rewrite -> wand_sepcon_adjoint.
 apply (allp_left _ tail).
 rewrite <- wand_sepcon_adjoint.
 (** 然后，用 [s2 ++ tail] 实例化左侧另一个量化的 [tail0]。 *)
 rewrite sepcon_comm, -> wand_sepcon_adjoint.
 apply (allp_left _ (s2 ++ tail)).
 rewrite <- wand_sepcon_adjoint, sepcon_comm.
 (** 最后，用 wand_frame_ver 完成证明。 *)
 rewrite <- app_assoc.
 apply wand_frame_ver.
Qed.

(** 定理 [wlseg_wlseg] 与 [lseg_lseg] 形式相同。
 事实上，关于 [lseg] 与 [wlseg] 的性质非常相似。
 下列练习证明 [singleton_lseg] 与 [lseg_list]
 的对应物。 *)

(** **** Exercise: 2 stars, standard: (singleton_wlseg) *)
Lemma singleton_wlseg: forall (a: val) (x y: val),
  data_at Tsh t_list (a, y) x |-- wlseg [a] x y.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard: (wlseg_list) *)
Lemma wlseg_list: forall (s1 s2: list val) (x y: val),
  wlseg s1 x y * listrep s2 y |-- listrep (s1 ++ s2) x.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 用 [wlseg] 证明 [append] 函数 *)

(** 现在，我们准备好重新证明 C 程序 [append] 的正确性。
    这一次，我们将用 [wlseg] 来书写【循环不变式|Loop Invariant】。 *)

(** **** Exercise: 3 stars, standard: (body_append_alter2) *)
Lemma body_append_alter2: semax_body Vprog Gprog f_append append_spec.
Proof.
start_function.
forward_if. (* if (x == NULL) *)
- (* then 分支 *)
  rewrite (listrep_null _ x) by auto.
  (* FILL IN HERE *) admit.
- (* else 分支 *)
  rewrite (listrep_nonnull _ x) by auto.
  Intros h r u.
  forward. (* t = x; *)
  forward. (* u = t -> tail; *)
  (** 这里我们用 [wlseg] 表示列表段。 *)
  forward_while
    (EX s1a: list val, EX b: val, EX s1c: list val, EX t: val, EX u: val,
       PROP (s1 = s1a ++ b :: s1c)
       LOCAL (temp _x x; temp _t t; temp _u u; temp _y y)
       SEP (wlseg s1a x t;
            data_at Tsh t_list (b, u) t;
            listrep s1c u;
            listrep s2 y))%assert.
 + (* 当前断言蕴含循环不变式 *)
   (** 要从当前断言导出循环不变式，关键在于
     引入 [wlseg]。这里 [emp_wlseg] 可能对你有帮助。 *)
  (* FILL IN HERE *) admit.
 + (* 循环测试可安全执行 *)
     entailer!.
 + (* 循环体保持不变式 *)
   (** 沿循环体逐步 [forward]；在此过程中你需要对当前断言
  做其他变换，以揭示继续 [forward] 的机会。
  在循环体末尾，你需要证明 [s1a] 的列表段与 [b] 的
  单元素单元构成一条更长的列表段，其内容为
  [s1a ++ b :: nil]。这里 [singleton_wlseg] 与
  [wlseg_wlseg] 可能有用。 *)
  (* FILL IN HERE *) admit.
 + (* 循环之后 *)
   (** 对 return 命令做符号执行之后，你需要把三样东西
    拼成一条完整的链表：
    [s1a] 的列表段、[b] 的单元素单元，以及 [s2] 的另一条链表。
    新链表的内容是 [s1a ++ b :: s2]。
    这里 [singleton_wlseg] 与 [wlseg_list] 可能有用。 *)
  (* FILL IN HERE *) admit.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 一般思想：魔杖即框架 *)

(** 让我们回顾上面的证明脚本。循环之前，我们先从 [emp]
 导出 [wlseg [] x x]。循环体每迭代一次，我们就把一片
 单元素列表段 [wlseg [b] t u] 合并进去。退出循环时，
 我们得到 [wlseg [s1a] x t]，其中 [s1 = s1a ++ [b]]。
 最终，这个列表段与尾部 [listrep ([b] ++ s2) t] 合并，
 得到 [listrep (s1 ++ s2) x]。

 从列表段在证明中被引入之处，到列表段被合并消去之处，
 C 程序从未修改该 [wlseg] 谓词所描述的子内存。
 在分离逻辑中，这样的【分离合取项|Separating Conjunct】称为「框架」。
 因此，这里的一般思想是：用魔杖表达式描述部分数据结构。
 该魔杖表达式将在程序验证中充当框架。

 在 [body_append_alter2] 的证明中，我们只需要 [wlseg] 的
 四条性质：[emp_wlseg]、[singleton_wlseg]、[wlseg_wlseg]
 与 [wlseg_list]。它们用于引入、合并与消去 [wlseg] 谓词。
 下面是一些超越这些具体规则的一般模式。 *)

Lemma wandQ_frame_elim_mpred: forall {A: Type} (P Q: A -> mpred) (a: A),
  (ALL x : A, P x -* Q x) * P a |-- Q a.
Proof.
  intros.
  rewrite -> wand_sepcon_adjoint.
  apply (allp_left _ a).
  apply derives_refl.
Qed.

(** 下一引理名字中的 ver 代表魔杖框架的「纵向组合」。
   一个魔杖框架嵌套在另一个之内。  *)
Lemma wandQ_frame_ver_mpred: forall {A: Type} (P Q R: A -> mpred),
  (ALL x : A, P x -* Q x) * (ALL x: A, Q x -* R x) |-- ALL x: A, P x -* R x.
Proof.
  intros.
  apply allp_right; intro a.
  rewrite -> wand_sepcon_adjoint.
  apply (allp_left _ a).
  rewrite <- wand_sepcon_adjoint.
  rewrite sepcon_comm, -> wand_sepcon_adjoint.
  apply (allp_left _ a).
  rewrite <- wand_sepcon_adjoint, sepcon_comm.
  apply wand_frame_ver.
Qed.

(* ================================================================= *)
(** ** 案例研究：链表盒的列表段 *)

(** 在下列练习中，你将把魔杖即框架的方法
   应用到略有不同的数据结构上。

   考虑下面的 C 函数 [append2]。

struct list * append2 (struct list * x, struct list * y) {
  struct list **retp, **curp;
  retp = & x;
  curp = & x;
  while ( *curp != NULL ) {
    curp = & (( *curp ) -> tail);
  }
  *curp = y;
  return *retp;
}

 作为对照，这是 [append]。

struct list *append (struct list *x, struct list *y) {
  struct list *t, *u;
  if (x==NULL)
    return y;
  else {
    t = x;
    u = t->tail;
    while (u!=NULL) {
      t = u;
      u = t->tail;
    }
    t->tail = y;
    return x;
  }
}

  在 [append] 中，[u] 在每次迭代之后总等于 [t -> tail]。
  退出循环时，[u] 的值总是空；这并不重要。
  更重要的是空值从中载入的那个地址。
  一个新值将被存入内存中的那个位置。
  程序变量 [t] 用来记住那个地址。

  C 函数 [append2] 以另一种方式实现链表拼接。
  在该函数中，[curp] 的值不是链表中的一个地址。
  它记录的是链表地址被存放于内存何处。具体来说，
  当 [curp] 指向头指针 [x] 时，[curp] 的值是 [x] 的地址。
  当 [curp] 指向某个中间链表结点时，[curp] 的值是
  前驱结点 [tail] 字段的地址。用这种实现，
  我们不必在开头测试 [x] 是否为空。

  下面的分离逻辑谓词定义了这个数据结构。 *)

Definition t_list_box := tptr t_list.

Definition listboxrep (contents: list val) (x: val) :=
  EX y: val, data_at Tsh t_list_box y x * listrep contents x.

Definition lbseg (contents: list val) (x y: val) :=
  ALL tail: list val, listboxrep tail y -* listboxrep (contents ++ tail) x.

(** 此前我们已经表明，通过证明 [emp_wlseg]、[singleton_wlseg]、
  [wlseg_list] 与 [wlseg_wlseg]，我们可以引入、消去与合并
  魔杖表达式。现在，你的任务是证明 [lbseg] 的性质。
  提示：证明 [wlseg] 的性质与证明 [lbseg] 的性质
  应当非常相似。 *)

(** **** Exercise: 1 star, standard: (emp_lbseg)

    从 [emp] 引入魔杖表达式 [lbseg]。 *)
Lemma emp_lbseg: forall (x: val),
  emp |-- lbseg [] x x.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard: (lbseg_lbseg)

    合并两条魔杖表达式。 *)
Lemma lbseg_lbseg: forall (s1 s2: list val) (x y z: val),
  lbseg s2 y z * lbseg s1 x y |-- lbseg (s1 ++ s2) x z.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard: (listbox_lbseg)

    消去魔杖表达式。 *)
Lemma listbox_lbseg: forall (s1 s2: list val) (x y: val),
  lbseg s1 x y * listboxrep s2 y |-- listboxrep (s1 ++ s2) x.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 比较与联系：[lseg] 与 [wlseg] *)

(** 我们已经展示了定义列表段分离逻辑谓词的两种不同方式。
  在 [Verif_append1] 中我们用列表上的递归定义它。
  本章中我们使用量化的魔杖表达式。自然要问：
  [lseg] 与 [wlseg] 之间是什么关系？它们彼此等价吗？
  下列定理可以给出简要回答。 *)

(** 首先，递归定义的 [lseg] 是比 [wlseg] 逻辑上更强的
  谓词。 *)
Lemma lseg2wlseg: forall s x y, lseg s x y |-- wlseg s x y.
Proof.
  intros.
  unfold wlseg.
  apply allp_right; intros tail.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (lseg_list s tail x y).
  apply derives_refl.
Qed.

(** 在某些特殊情形下，[wlseg] 也蕴含 [lseg]。 *)
Lemma wlseg2lseg_nullval: forall s x, wlseg s x nullval |-- lseg s x nullval.
Proof.
  intros.
  unfold wlseg.
  apply allp_left with (@nil val).
  unfold listrep at 1.
  rewrite prop_true_andp by auto.
  entailer!.
  rewrite app_nil_r.

  (** 此时证明目标的形式是：一条魔杖表达式蕴含某个
  不含魔杖的断言。通常这是艰巨的任务，因为左侧
  没有好办法消去魔杖。但这个证明目标很特殊。
  我们可以在左侧添加一条额外的分离合取项 [emp]，
  并用 [modus_ponens_wand] 消去魔杖。 *)
  rewrite <- (emp_sepcon (emp -* listrep s x)).
  sep_apply (modus_ponens_wand emp (listrep s x)).

  (** 然后，就容易了！ *)
  apply listrep2lseg.
Qed.

(** 把上面两条引理合起来，我们知道
  到空的 [wlseg] 等于 [lseg]。 *)
Lemma wlseg_nullval: forall s x, wlseg s x nullval = lseg s x nullval.
Proof.
  intros.
  apply pred_ext.
  + apply wlseg2lseg_nullval.
  + apply lseg2wlseg.
Qed.

Corollary wlseg_listrep_equiv: forall s x, wlseg s x nullval = listrep s x.
Proof.
  intros.
  rewrite wlseg_nullval, lseg_listrep_equiv.
  reflexivity.
Qed.

(** 然而，[wlseg] 一般并不蕴含 [lseg]。如上所述，
  在左侧消去魔杖很困难。当 [y <> nullval] 时，
  我们无法实例化 [(wlseg s x y)] 中全称量化的变量
  [tail] 以得到 [emp -* _] 的形式。
  下面是从 [wlseg] 到 [lseg] 的一般蕴含关系的一个反例。
  一方面，我们有
  [data_at_ Tsh t_list y |-/- lseg [a] x y]。
  另一方面，[data_at_ Tsh t_list y |-- wlseg [a] x y]。
  见下列定理： *)

Lemma wlseg_weird: forall a x y,
  data_at_ Tsh t_list y |-- wlseg [a] x y.
Proof.
  intros.
  unfold wlseg.
  apply allp_right; intros s.
  rewrite <- wand_sepcon_adjoint.
  destruct s.
  + unfold listrep at 1.
    entailer!.
    destruct H as [H _].
    contradiction.
  + unfold listrep at 1; fold listrep.
    Intros u.
    sep_apply (data_at_conflict Tsh t_list (default_val t_list) (v, u) y); auto.
    entailer!.
Qed.

(* 2026-11-26 15:15 *)
