(** * Verif_append1: 列表段 *)

(** 这里是一个小程序 [append.c]

    #include <stddef.h>

    struct list {int head; struct list *tail;};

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

  本章将学习验证这个原地链表拼接操作。
  程序会拆掉原来的两条列表，
  并构造出一条新列表，即二者的连接。
  与前面几章一样，我们导入 VST 与该 C 程序的 AST。 *)

Require VC.Preface. (* 检查 VST 的正确版本 *)

Require Import VST.floyd.proofauto.
Require Import VC.append.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(* ================================================================= *)
(** ** [append] 函数的规约 *)

(** 这里只是照搬我们在 [Verif_reverse] 中定义过的内容 *)

Definition t_list := Tstruct _list noattr.

Fixpoint listrep (sigma: list val) (p: val) : mpred :=
 match sigma with
 | h::hs =>
    EX y:val,
      data_at Tsh t_list (h,y) p  *  listrep hs y
 | nil =>
    !! (p = nullval) && emp
 end.

Arguments listrep sigma p : simpl never.

(** 这样我们就能轻松描述这个 [append] 的功能。 *)

Definition append_spec :=
 DECLARE _append
  WITH x: val, y: val, s1: list val, s2: list val
  PRE [ tptr t_list , tptr t_list]
     PROP()
     PARAMS (x; y)
     SEP (listrep s1 x; listrep s2 y)
  POST [ tptr t_list ]
    EX r: val,
     PROP()
     RETURN(r)
     SEP (listrep (s1++s2) r).

Definition Gprog : funspecs := [ append_spec ].

(* ================================================================= *)
(** ** 列表段 *)

(** 验证这个程序时，关键一步是找出
  正确的【循环不变式|Loop Invariant】。
  如果我们试着模拟这个程序，尤其是其中的循环，
  可能会想要一个能用下图说明的循环不变式。

    （下面的图最好用等宽字体展示。）

        +---+---+            +---+---+   +---+---+   +---+---+
  x ==> |   |  ===> ... ===> |   | t ==> | b | u ==> |   |  ===> ...
        +---+---+            +---+---+   +---+---+   +---+---+

      | <========= s1a =========> |       (b)       | <==== s1c ====>
      | <============================= s1 ==========================> |

        +---+---+   +---+---+   +---+---+
  y ==> |   |  ===> |   |   ==> |   |  ===> ...
        +---+---+   +---+---+   +---+---+

      | <================ s2 =================> |
>> *)

(** 要描述这个循环不变式，我们需要一条【分离逻辑|Separation Logic】谓词，
  来描述从地址 [x] 到地址 [t]、内容为 [s1a] 的部分链表。
  这必须是一条不同于 [listrep] 的新谓词。
  因为 [listrep] 描述的是以 [NULL] 结尾的链表，而这里并非如此。
  我们把这条新谓词叫做 [lseg]，读作【列表段|List Segment】。 *)

Fixpoint lseg (contents: list val) (x z: val) : mpred :=
  match contents with
  | nil => !! (x = z) && emp
  | h::hs => EX y:val, data_at Tsh t_list (h, y) x * lseg hs y z
  end.

Arguments lseg contents x z : simpl never.

(** 现在我们可以证明关于 [lseg] 的一些有用性质。 *)

(** **** Exercise: 1 star, standard (singleton_lseg) *)
Lemma singleton_lseg: forall (a: val) (x y: val),
  data_at Tsh t_list (a, y) x |-- lseg [a] x y.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** 必须注意，[lseg s x y] 定义的部分链表
  可能带有环。例如，下图确实满足 [lseg [a; b] x y]。

    （下面的图最好用等宽字体展示。）

        +---+---+   +---+---+
  x ==> | a | y ==> | b | y ====+
        +---+---+   +- -+---+   |
                      ^         |
                      |         |
                      +=========+

 我们可以形式化地证明这一点。 *)

Lemma lseg_maybe_loop: forall (a b x y: val),
  data_at Tsh t_list (a, y) x * data_at Tsh t_list (b, y) y
  |-- lseg [a; b] x y.
Proof.
  intros.
  unfold lseg.
  Exists y.
  Exists y.
  entailer!.
Qed.

(** 我们对 [lseg] 的定义错了吗？答案是否定的。
  有环的 [lseg] 无法连接到非空链表。例如，我们可以证明

  data_at Tsh t_list (a, y) x * data_at Tsh t_list (b, y) y * listrep [c] y

  会导致矛盾。这里，前两个【分离合取项|Separating Conjunct】构成有环的 [lseg]，
  而第三个分离合取项是非空的 [listrep]。 *)

Lemma loopy_lseg_not_bad: forall (a b c x y: val),
  data_at Tsh t_list (a, y) x * data_at Tsh t_list (b, y) y * listrep [c] y
    |-- FF.
Proof.
  intros.
  unfold listrep.
  Intros u.
  subst.
Check (data_at_conflict Tsh t_list (c, nullval)).
  sep_apply (data_at_conflict Tsh t_list (c, nullval)).
  + auto.
  + entailer!.
Qed.

(** 重要提示！上面的证明演示了 [sep_apply]
 策略的用法。单步执行该部分证明，看看 [sep_apply] 做了什么。 *)

(** 现在我们可以证明关于部分链表与完整链表的
  下列定理。 *)

(** **** Exercise: 1 star, standard (lseg_lseg) *)
Lemma lseg_lseg: forall (s1 s2: list val) (x y z: val),
  lseg s1 x y * lseg s2 y z |-- lseg (s1 ++ s2) x z.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (lseg_list) *)
Lemma lseg_list: forall (s1 s2: list val) (x y: val),
  lseg s1 x y * listrep s2 y |-- listrep (s1 ++ s2) x.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** 能否换一种方式定义 [lseg]，从而禁止有环的情形？
   可以。我们在本章末尾讨论这一点。 *)

(* ================================================================= *)
(** ** [append] 函数的证明 *)

(** 在验证 [append] 的功能正确性之前，我们仍需
为分离逻辑谓词向提示数据库添加引理。
读者可以从 [Verif_reverse] 复制证明，
或直接跳到「重复内容的结尾」。 *)

Lemma listrep_local_facts:
  forall sigma p,
   listrep sigma p |--
   !! (is_pointer_or_null p /\ (p=nullval <-> sigma=nil)).
Proof.
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve listrep_local_facts : saturate_local.

Lemma listrep_valid_pointer:
  forall sigma p,
   listrep sigma p |-- valid_pointer p.
Proof.
(* FILL IN HERE *) Admitted.
#[export] Hint Resolve listrep_valid_pointer : valid_pointer.

(** （Verif_reverse.v 中重复内容到此结束） *)

(** 在 C 程序中，我们通过测试链表的头指针是否为空
 来判断该链表是否为空。因此，从分离合取项
 [listrep contents x] 出发，当知道 [x = nullval]
 （或 [x <> nullval]）时，证明 [contents = nil]
 （或 [contents <> nil]）是很有用的。
 下面两条引理陈述了这种关联。它们将在 C 函数 [append]
 的正确性证明中多次用到。 *)

(** **** Exercise: 1 star, standard (listrep_null) *)
Lemma listrep_null: forall contents x,
  x = nullval ->
  listrep contents x = !! (contents=nil) && emp.
Proof.
(** 提示：证明 [P=Q]（其中 P 与 Q 是 [mpred]）的一种方式
  是应用 [pred_ext]，然后证明 [P|--Q] 与 [Q|--P]。 *)
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (listrep_nonnull) *)
Lemma listrep_nonnull: forall contents x,
  x <> nullval ->
  listrep contents x =
    EX h: val, EX hs: list val, EX y:val,
      !! (contents = h :: hs) && data_at Tsh t_list (h, y) x * listrep hs y.
Proof.
(** 这里 [pred_ext] 又会派上用场。 *)
(* FILL IN HERE *) Admitted.
(** [] *)

(** 现在，让我们证明这个 [append] 函数是正确的。 *)

(** **** Exercise: 3 stars, standard (body_append) *)
Lemma body_append: semax_body Vprog Gprog f_append append_spec.
Proof.
start_function.
forward_if. (* if (x == NULL) *)
- (* then 分支 *)
  (** 这个 if-then 分支处理 [x] 为空的情形。
   此时 [s1] 应当是 [nil]。
   我们可以用 [listrep_null] 轻易推出这一点。
   该分支中其余的证明留作练习。 *)
  rewrite (listrep_null _ x) by auto.
  (* FILL IN HERE *) admit.
- (* else 分支 *)
  (** 这一次，我们知道 [x] 不为空；
     因此 [s1] 应当是非空的。 *)
  rewrite (listrep_nonnull _ x) by auto.
  Intros h r u.
  forward. (* t = x; *)
  forward. (* u = t -> tail; *)

  (** 符号执行两条赋值命令之后，我们到达 while 循环。
     如上所述，我们可以用下面的循环不变式来验证它。 *)
  forward_while
      ( EX s1a: list val, EX b: val, EX s1c: list val, EX t: val, EX u: val,
        PROP (s1 = s1a ++ b :: s1c)
        LOCAL (temp _x x; temp _t t; temp _u u; temp _y y)
        SEP (lseg s1a x t;
             data_at Tsh t_list (b, u) t;
             listrep s1c u;
             listrep s2 y))%assert.
 + (* 当前断言蕴含循环不变式 *)
      Exists (@nil val) h r x u.
      subst s1. entailer!. unfold lseg; entailer!.
 + (* 循环测试可安全执行 *)
      entailer!.
 +  (* 循环体保持不变式 *)
    (** 由循环条件为真这一事实，我们知道 [u] 不为空。
       因此我们可以把 [s1c] 表示成 [(c :: s1d)] 的形式。 *)
    clear h r u H0; rename u0 into u.
    rewrite (listrep_nonnull _ u) by auto.
    Intros c s1d z.
    forward. (* t = u; *)
    forward. (* u = t -> tail; *)

    (** 在循环体末尾，我们需要重新建立循环不变式。
       此时，内存布局可用下图说明。

    （下面的图最好用等宽字体展示。）

                                 new t       new u
                                   |           |
                                   |           |
                 +---+---+   +---+---+   +---+---+   +---+---+
  x ==> ... ===> |   | t ==> | b | u ==> | c | z ==> |   |  ===> ...
                 +---+---+   +---+---+   +---+---+   +---+---+

      | <===== s1a =====> |   (b)         (c)      | <==== s1d ====>
      | <========== new s1a ========> |  (new b)   | <== new s1c ==> |

        +---+---+   +---+---+   +---+---+
  y ==> |   |  ===> |   |   ==> |   |  ===> ...
        +---+---+   +---+---+   +---+---+
      | <================ s2 =================> |

 从这里可以看出，[s1a ++ b :: nil] 应当是 [s1a] 的新值；
 [c] 应当是 [b] 的新值；[s1d] 应当是 [s1c] 的新值；
 [u] 应当是 [t] 的新值；而 [z] 应当是 [u] 的新值。
 下一条命令据此实例化循环不变式中存在量化的变量。 *)

   Exists ((s1a ++ b :: nil),c,s1d,u,z). unfold fst, snd.

  (** 这一次，[entailer!] 不能直接解决这个证明目标，
 而是留下两个化简后的证明目标。它们的证明留给读者，
 使用 [app_assoc]、[singleton_lseg] 与 [lseg_lseg]。 *)
    entailer!.
    * (* FILL IN HERE *) admit.
    * (* FILL IN HERE *) admit.
 + (* 循环之后 *)
   (** 退出循环后，循环条件必为假。
    此时 [u] 是空指针。于是 [s1c = nil] 且 [s1 = s1a ++ [b]]。 *)
  clear h r u H0; rename u0 into u.
  rewrite (listrep_null s1c) by auto.
  Intros.
  subst s1c.

  (** 其余的证明是标准的。提示：[singleton_lseg]、
    [lseg_lseg] 和/或 [lseg_list] 可能有用。 *)
  (* FILL IN HERE *) admit.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 额外习题：关于列表段的更多证明 *)

(** 为了验证 C 函数 [append]，只需三条关于 [lseg] 的
 分离逻辑证明规则就够了：[singleton_lseg]、[lseg_lseg]
 与 [lseg_list]。下列练习是 [lseg] 的其他重要性质。 *)

(** **** Exercise: 1 star, standard: (lseg2listrep) *)
Lemma lseg2listrep: forall s x,
  lseg s x nullval |-- listrep s x.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard: (listrep2lseg) *)
Lemma listrep2lseg: forall s x,
  listrep s x |-- lseg s x nullval.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

Corollary lseg_listrep_equiv: forall s x,
  lseg s x nullval = listrep s x.
Proof.
  intros.
  apply pred_ext.
  + apply lseg2listrep.
  + apply listrep2lseg.
Qed.

(** **** Exercise: 2 stars, standard: (lseg_lseg_inv) *)
Lemma lseg_lseg_inv: forall s1 s2 x z,
  lseg (s1 ++ s2) x z |-- EX y: val, lseg s1 x y * lseg s2 y z.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard: (loopy_lseg_no_connection) *)
Lemma loopy_lseg_no_connection: forall s1 s2 x y z,
  s1 <> nil ->
  s2 <> nil ->
  x = y ->
  lseg s1 x y * lseg s2 y z |-- FF.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 额外习题：无环列表段 *)

(** 在下列练习中，试着用另一条部分链表谓词
  重做上面的证明。

 我们已经提到，[lseg] 谓词允许有环结构，
 这相当反直觉。下面是禁止环的另一种定义： *)

Fixpoint nt_lseg (contents: list val) (x z: val) : mpred :=
  match contents with
  | nil => !! (x = z) && emp
  | h::hs => EX y:val, !! (x <> z)
                   && data_at Tsh t_list (h, y) x * nt_lseg hs y z
  end.

Arguments nt_lseg contents x z : simpl never.

(** 这里「nt」意为「不触碰」（no-touch）。 *)

(** [nt_lseg] 与 [lseg] 的差别在于非空情形下
  多出的命题 [x <> z]。[nt_lseg] 中的这条额外子句
  防止了环结构。

  [nt_lseg] 与 [lseg] 的证明论也略有不同。
  下图表明 [lseg_lseg] 的对应物并不成立！

        +---+---+   +---+---+   +---+---+   +---+---+
  x ==> | a | u ==> | b | y ==> | c | v ==> | d | u ===+
        +---+---+   +- -+---+   +---+---+   +---+---+  |
                      ^                                |
                      |                                |
                      +================================+

  在此例中，[ [a; b] ] 与 [ [c; d] ] 都存放在无环的
  部分链表中，但它们的连接却并非如此。
  一般而言，若 [(nt_lseg s1 x y)] 与 [(nt_lseg s2 y z)]
  描述两条无环的部分链表，断言

    (nt_lseg s1 x y * nt_lseg s2 y z)

  不能保证该结构无环。具体来说，地址 [z]
  可能已被 [(nt_lseg s1 x y)] 使用。换句话说，

   nt_lseg s1 x y * nt_lseg s2 y z |-/- nt_lseg (s1 ++ s2) x z
*)

(** 对于 [nt_lseg]，下列证明规则有用。 *)

(** **** Exercise: 2 stars, standard, optional (nt_lseg) *)
Lemma singleton_nt_lseg: forall (contents: list val) (a x y: val),
  data_at Tsh t_list (a, y) x * listrep contents y |--
  nt_lseg [a] x y * listrep contents y.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (singleton_nt_lseg') *)
Lemma singleton_nt_lseg': forall (a b x y z: val),
  data_at Tsh t_list (a, y) x * data_at Tsh t_list (b, z) y |--
  nt_lseg [a] x y * data_at Tsh t_list (b, z) y.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (nt_lseg_nt_lseg) *)
Lemma nt_lseg_nt_lseg: forall (s1 s2: list val) (a x y z u: val),
  nt_lseg s1 x y * nt_lseg s2 y z * data_at Tsh t_list (a, u) z |--
  nt_lseg (s1 ++ s2) x z * data_at Tsh t_list (a, u) z.
Proof.
(** 提示：本引理展示了最经典的例子，其中激进的 [cancel]
  可能把可证的目标变成不可证的目标。因此，
  你可能需要在某处使用 [entailer] 而非 [entailer!]。 *)
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (nt_lseg_list) *)
Lemma nt_lseg_list: forall (s1 s2: list val) (x y: val),
  nt_lseg s1 x y * listrep s2 y |-- listrep (s1 ++ s2) x.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** 现在，我们将在循环不变式中用 [nt_lseg] 而非 [lseg]
来证明 [body_append]。 *)

(** **** Exercise: 3 stars, standard, optional (body_append_alter1) *)
Lemma body_append_alter1: semax_body Vprog Gprog f_append append_spec.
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
 (** 现在用 [forward_while] 验证这个 while 循环。记住，
  [forward_while] 会生成四个证明目标：
  当前前置条件蕴含循环不变式；循环测试可安全执行；
  循环体保持不变式；以及循环之后命令的正确性。 *)
(* FILL IN HERE *) Admitted.
(** [] *)

(* 2026-11-26 15:15 *)
