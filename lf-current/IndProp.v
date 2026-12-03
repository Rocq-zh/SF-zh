(** * IndProp: 归纳定义的命题 *)

Set Warnings "-notation-overridden".
From LF Require Export Logic.

(* ################################################################# *)
(** * 归纳定义的命题 *)

(** 在 [Logic] 一章中，我们学过多种写命题的方式：合取、
    析取、存在量词，等等。

    本章再引入一种新工具：
    【归纳定义的命题|Inductively Defined Propositions】。

    先看几个例子…… *)

(* ================================================================= *)
(** ** 示例：考拉兹猜想 *)

(** 【考拉兹猜想|Collatz Conjecture】是数论中一个著名的开放问题。

    它的陈述很简单。首先，我们在自然数上定义函数 [csf]
    （[csf] 即「【考拉兹步骤函数|Collatz Step Function】」）： *)

Fixpoint div2 (n : nat) : nat :=
  match n with
    0 => 0
  | 1 => 0
  | S (S n) => S (div2 n)
  end.

Definition csf (n : nat) : nat :=
  if even n then div2 n
  else (3 * n) + 1.

(** 接下来，我们来看看对某个给定的起始数字反复应用 [csf] 会发生什么。
  例如，[csf 12] 是 [6]，[csf 6] 是 [3]，因此通过反复应用 [csf]，
  我们得到序列 [12, 6, 3, 10, 5, 16, 8, 4, 2, 1]。

  同样地，若从 [19] 开始，则会得到更长的序列 [19, 58, 29, 88,
  44, 22, 11, 34, 17, 52, 26, 13, 40, 20, 10, 5, 16, 8, 4, 2, 1]。

  这两个序列最终都会到达 [1]。考拉兹提出的问题是：从任意正自然数
  开始的序列，是否都保证最终到达 [1]？ *)

(** 要在 Rocq 中形式化这个问题，可以先试定义一个【递归函数|Recursive Function】，
    计算这样的序列到达 [1] 所需的总步数。 *)

Fail Fixpoint reaches1_in (n : nat) : nat :=
  if n =? 1 then 0
  else 1 + reaches1_in (csf n).

(** 这样的定义在标准编程语言里可以写，但 Rocq 的【终止检查器|Termination Checker】
  会拒绝它：递归调用的实参 [csf n] 并不比 [n]「显然更小」。

  这限制并非毫无意义：Rocq 中的函数必须是【全函数|Total Function】，
  才能保证【逻辑一致性|Logical Consistency】。

  而且这不是靠设计一个更聪明的终止检查器就能解决的：
  判定这个函数是否为全函数，就等价于解决考拉兹猜想！ *)

(** 另一个想法：把「在考拉兹序列中最终到达 [1]」表示成关于数字的
  【递归定义的性质|Recursively Defined Property】[Collatz_holds_for : nat -> Prop]。 *)

Fail Fixpoint Collatz_holds_for (n : nat) : Prop :=
  match n with
  | 0 => False
  | 1 => True
  | _ => if even n then Collatz_holds_for (div2 n)
                   else Collatz_holds_for ((3 * n) + 1)
  end.

(** 这个递归函数同样会被终止检查器拒绝：原则上我们可以说服 Rocq
  认定 [div2 n] 比 [n] 小，却绝无可能说服它认定 [(3 * n) + 1]
  比 [n] 小！ *)

(** 幸运的是，还有另一种做法：把「在考拉兹序列中最终到达 [1]」
  表示成关于数字的【归纳定义的性质|Inductively Defined Property】。
  直观地说，这个性质由一组规则定义：

                  ------------------- (Chf_one)
                  Collatz_holds_for 1

     even n = true      Collatz_holds_for (div2 n)
     --------------------------------------------- (Chf_even)
                     Collatz_holds_for n

     even n = false    Collatz_holds_for ((3 * n) + 1)
     ------------------------------------------------- (Chf_odd)
                    Collatz_holds_for n

    因此，有三种方式可以证明数字 [n] 最终会在考拉兹序列中到达 1：
      - [n] 是 1；
      - [n] 是偶数，并且 [div2 n] 最终会到达 1；
      - [n] 是奇数，并且 [(3 * n) + 1] 最终会到达 1。
*)
(** 用这些规则构造有限推导，就能证明某数字会到达 1。
  例如，下面是证明 12 到达 1 的推导（其中省略了偶数性/奇数性的前提）：

                    -------------------- (Chf_one)
                    Collatz_holds_for 1
                    -------------------- (Chf_even)
                    Collatz_holds_for 2
                    -------------------- (Chf_even)
                    Collatz_holds_for 4
                    -------------------- (Chf_even)
                    Collatz_holds_for 8
                    -------------------- (Chf_even)
                    Collatz_holds_for 16
                    -------------------- (Chf_odd)
                    Collatz_holds_for 5
                    -------------------- (Chf_even)
                    Collatz_holds_for 10
                    -------------------- (Chf_odd)
                    Collatz_holds_for 3
                    -------------------- (Chf_even)
                    Collatz_holds_for 6
                    -------------------- (Chf_even)
                    Collatz_holds_for 12
*)

(** 形式化地说，[Collatz_holds_for]
  这一性质在 Rocq 中是【归纳定义的|Inductively Defined】：*)

Inductive Collatz_holds_for : nat -> Prop :=
  | Chf_one : Collatz_holds_for 1
  | Chf_even (n : nat) : even n = true ->
                         Collatz_holds_for (div2 n) ->
                         Collatz_holds_for n
  | Chf_odd (n : nat) :  even n = false ->
                         Collatz_holds_for ((3 * n) + 1) ->
                         Collatz_holds_for n.

(** 这里我们用 Rocq 的 [Inductive] 定义机制来刻画
  「考拉兹猜想对……成立」这一性质，办法是列出它能成立的三种方式：
  (1) 对 [1] 成立；(2) 若对 [div2 n] 成立且 [n] 为偶数，则对 [n] 成立；
  (3) 若对 [(3 * n) + 1] 成立且 [n] 为奇数，则对 [n] 成立。
  这个 Rocq 定义与上面非形式化写出的三条规则直接对应。 *)

(** 对特定数字，现在可以证明考拉兹序列会到达 [1]
  （本章后面会细看它是如何工作的）： *)

Example Collatz_holds_for_12 : Collatz_holds_for 12.
Proof.
  apply Chf_even. reflexivity. simpl.
  apply Chf_even. reflexivity. simpl.
  apply Chf_odd. reflexivity. simpl.
  apply Chf_even. reflexivity. simpl.
  apply Chf_odd. reflexivity. simpl.
  apply Chf_even. reflexivity. simpl.
  apply Chf_even. reflexivity. simpl.
  apply Chf_even. reflexivity. simpl.
  apply Chf_even. reflexivity. simpl.
  apply Chf_one.
Qed.

(** 于是，考拉兹猜想可以表述为：从任意正自然数出发的序列
  最终都会到达 [1]： *)

Conjecture collatz : forall n, n <> 0 -> Collatz_holds_for n.

(** 若能证明这个猜想，你在数论上的前途将一片光明！
    但也别在它上面花太久：它自 1937 年起就一直悬而未决。 *)

(* ================================================================= *)
(** ** 示例：用于比较数字的二元关系 *)

(** 集合 [X] 上的一个二元【关系|Relation】具有 Rocq 类型 [X -> X -> Prop]。
    它是一族由 [X] 的两个元素参数化的命题，即关于 [X] 中元素对的命题。 *)

(** 例如，[nat] 上熟悉的二元关系 [le : nat -> nat -> Prop]
    （小于或等于）可由下面两条规则归纳定义： *)

(**

                           ------ (le_n)
                           le n n

                           le n m
                         ---------- (le_S)
                         le n (S m)
*)
(** 这些规则说明，要表明一数小于等于另一数，有两种方式：
    要么看到它们是同一个数；要么在第二个数形如 [S m] 时，
    给出第一个数小于等于 [m] 的证据。 *)

(** 这对应于 Rocq 中如下的归纳定义： *)

Module LePlayground.

Inductive le : nat -> nat -> Prop :=
  | le_n (n : nat)   : le n n
  | le_S (n m : nat) : le n m -> le n (S m).

Notation "n <= m" := (le n m) (at level 70).

(** 这个定义比我们在 [Basics] 中定义的布尔函数
    [leb] 更简单、也更优雅。和往常一样，[le] 与 [leb] 是等价的，
    稍后还会有一个关于这一点的练习。 *)

Example le_3_5 : 3 <= 5.
Proof.
  apply le_S. apply le_S. apply le_n. Qed.

End LePlayground.

(* ================================================================= *)
(** ** 示例：传递闭包 *)

(** 另一个示例：关系 [R] 的【传递闭包|Transitive Closure】
    是包含 [R] 且满足传递性的最小关系。它可以由下面两条规则来定义：

                     R x y
                ---------------- (t_step)
                clos_trans R x y

       clos_trans R x y    clos_trans R y z
       ------------------------------------ (t_trans)
                clos_trans R x z

    在 Rocq 中，它看起来如下所示：
*)

Inductive clos_trans {X: Type} (R: X->X->Prop) : X->X->Prop :=
  | t_step (x y : X) :
      R x y ->
      clos_trans R x y
  | t_trans (x y z : X) :
      clos_trans R x y ->
      clos_trans R y z ->
      clos_trans R x z.

(** 例如，假设我们在一群人上定义一个【父母关系|Parent Of Relation】…… *)

Inductive Person : Type := Sage | Cleo | Ridley | Moss.

Inductive parent_of : Person -> Person -> Prop :=
  po_SC : parent_of Sage Cleo
| po_SR : parent_of Sage Ridley
| po_CM : parent_of Cleo Moss.

(** 在这个示例中，[Sage] 是 [Cleo] 和 [Ridley] 的父母；
    而 [Cleo] 是 [Moss] 的父母。 *)

(** [parent_of] 关系不是传递的，但我们可以把【祖先关系|Ancestor Of Relation】
   定义成它的传递闭包： *)

Definition ancestor_of : Person -> Person -> Prop :=
  clos_trans parent_of.

(** 下面是一个推导，表明 Sage 是 Moss 的祖先：

---------------------(po_SC)   ---------------------(po_CM)
 parent_of Sage Cleo            parent_of Cleo Moss
---------------------(t_step)  ---------------------(t_step)
ancestor_of Sage Cleo          ancestor_of Cleo Moss
----------------------------------------------------(t_trans)
                ancestor_of Sage Moss
*)

Example ancestor_of_ex : ancestor_of Sage Moss.
Proof.
  unfold ancestor_of. apply t_trans with Cleo.
  - apply t_step. apply po_SC.
  - apply t_step. apply po_CM. Qed.

(** 即便关系 R 可判定（例如下面的 [cms]），
    计算其传递闭包仍可能不可判定。所以一般不能指望
    把传递闭包定义成布尔函数。幸运的是，
    Rocq 允许把传递闭包定义成归纳关系。

    一般说来，二元关系的传递闭包无法用【一阶逻辑|First-Order Logic】
    表达。但 Rocq 的逻辑强大得多，可以轻松定义这类归纳关系。 *)

(* ================================================================= *)
(** ** 示例：自反与传递闭包 *)

(** 再举一例：关系 [R] 的【自反与传递闭包|Reflexive and Transitive Closure】
    是包含 [R] 且既自反又传递的最小关系。它可以由下面三条规则来定义
    （其中我们为 [clos_trans] 添加了一条自反性规则）：

                        R x y
                --------------------- (rt_step)
                clos_refl_trans R x y

                --------------------- (rt_refl)
                clos_refl_trans R x x

     clos_refl_trans R x y    clos_refl_trans R y z
     ---------------------------------------------- (rt_trans)
                clos_refl_trans R x z
*)

Inductive clos_refl_trans {X: Type} (R: X->X->Prop) : X->X->Prop :=
  | rt_step (x y : X) :
      R x y ->
      clos_refl_trans R x y
  | rt_refl (x : X) :
      clos_refl_trans R x x
  | rt_trans (x y z : X) :
      clos_refl_trans R x y ->
      clos_refl_trans R y z ->
      clos_refl_trans R x z.

(** 例如，这使得考拉兹猜想可以有另一种等价的定义。
    首先，我们定义一个与「考拉兹步骤函数」[csf] 对应的二元关系： *)

Definition cs (n m : nat) : Prop := csf n = m.

(** 把考拉兹步骤关系与自反传递闭包运算结合，可定义
    【考拉兹多步|Collatz Multi-Step】关系（[cms]），它表示
    数字 [n] 经零步或多步考拉兹步骤到达另一数字 [m]： *)

Definition cms n m := clos_refl_trans cs n m.
Conjecture collatz' : forall n, n <> 0 -> cms n 1.

(** 与直接定义的 [Collatz_holds_for] 只有线性推导不同，
    用 [clos_refl_trans] 定义的 [cms] 关系可以给出更有趣的推导：

csf 16 = 8         csf 8 = 4         csf 4 = 2         csf 2 = 1
--------(rt_step)  -------(rt_step)  -------(rt_step)  -------(rt_step)
cms 16 8           cms 8 4           cms 4 2           cms 2 1
-------------------------(rt_trans)  ------------------------(rt_trans)
        cms 16 4                              cms 4 1
        ---------------------------------------------(rt_trans)
                           cms 16 1
*)

(** **** 练习： 1 star，标准，可选 (clos_refl_trans_sym)

    你会如何修改上面的 [clos_refl_trans] 定义，
    以便定义自反、对称与传递闭包？ *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 示例：排列 *)

(** 熟悉的数学概念【排列|Permutation】也可以优雅地表述为一种归纳关系。
    为简单起见，我们只关注恰好含三个元素的列表的排列。

    我们可以用下面的规则来定义这类排列：

               --------------------- (perm3_swap12)
               Perm3 [a;b;c] [b;a;c]

               --------------------- (perm3_swap23)
               Perm3 [a;b;c] [a;c;b]

            Perm3 l1 l2       Perm3 l2 l3
            ----------------------------- (perm3_trans)
                     Perm3 l1 l3

    例如，我们可以如下推导出 [Perm3 [1;2;3] [3;2;1]]：

    --------(perm_swap12)  ---------------------(perm_swap23)
    Perm3 [1;2;3] [2;1;3]  Perm3 [2;1;3] [2;3;1]
    ------------------------------(perm_trans)  ------------(perm_swap12)
        Perm3 [1;2;3] [2;3;1]                   Perm [2;3;1] [3;2;1]
        -----------------------------------------------------(perm_trans)
                          Perm3 [1;2;3] [3;2;1]
*)

(** 这个定义是说：
      - 若 [l2] 可由交换 [l1] 的第一个与第二个元素得到，
        则 [l2] 就是 [l1] 的一个排列。
      - 若 [l2] 可由交换 [l1] 的第二个与第三个元素得到，
        则 [l2] 就是 [l1] 的一个排列。
      - 若 [l2] 是 [l1] 的一个排列，且 [l3] 是 [l2] 的一个排列，
        则 [l3] 就是 [l1] 的一个排列。 *)

(** 在 Rocq 中，[Perm3] 由如下归纳定义给出： *)

Inductive Perm3 {X : Type} : list X -> list X -> Prop :=
  | perm3_swap12 (a b c : X) :
      Perm3 [a;b;c] [b;a;c]
  | perm3_swap23 (a b c : X) :
      Perm3 [a;b;c] [a;c;b]
  | perm3_trans (l1 l2 l3 : list X) :
      Perm3 l1 l2 -> Perm3 l2 l3 -> Perm3 l1 l3.

(** **** 练习： 1 star，标准，可选 (perm)

    根据这个定义，[[1;2;3]] 是它自身的一个排列吗？ *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 示例：偶数性（重温） *)

(** 此前我们已经见过两种表述「[n] 为偶数」的方式：

      (1) [even n = true]（使用递归布尔函数 [even]），或者

      (2) [exists k, n = double k]（使用存在量词）。 *)

(** 第三种说法是：若能用下面两条规则【建立|Establish】一个数的偶数性，
    就说这个数是偶数；本章会把这一说法用作简单的贯穿示例：

                          ---- (ev_0)
                          ev 0

                          ev n
                      ------------ (ev_SS)
                      ev (S (S n))
*)

(** 直观地说，这些规则是说：
       - 数字 [0] 是偶数。
       - 若 [n] 是偶数，则 [S (S n)] 也是偶数。 *)

(**（这样定义偶数性也许有点令人困惑：
    我们已经见过两种不错的定义。之所以用它作贯穿始终的例子，
    是因为它既简单又紧凑。不过很快就会回到上面那些更有说服力的例子。） *)

(** 为了展示这个新的偶数性定义如何起作用，设想用它证明 [4] 是偶数：

                           ---- (ev_0)
                           ev 0
                       ------------ (ev_SS)
                       ev (S (S 0))
                   -------------------- (ev_SS)
                   ev (S (S (S (S 0))))
*)

(** 换句话说，要证 [4] 是偶数，按 [ev_SS] 规则，
    只需证 [2] 是偶数。而这一步又由 [ev_SS] 规则保证，
    只要我们能证 [0] 是偶数。最后这一事实直接来自 [ev_0] 规则。 *)

(** 可以把上面的偶数性非形式定义改写成正式的 [Inductive] 声明：
    每一种「数为偶数的方式」都对应一个单独的【构造子|Constructor】： *)

Inductive ev : nat -> Prop :=
  | ev_0                       : ev 0
  | ev_SS (n : nat) (H : ev n) : ev (S (S n)).

(** 这类定义与此前用 [Inductive] 定义 [nat]、[list] 等归纳数据
    类型颇有不同。首先，定义的不是某个 [Type]（如 [nat]），
    也不是返回 [Type] 的函数（如 [list]），而是从 [nat] 到
    [Prop] 的函数，也就是数字的性质。真正新颖之处在于：
    由于 [ev] 的 [nat] 参数出现在第一行冒号的【右侧】，
    它在不同构造子的类型中可以取【不同】的值：[ev_0] 的类型中是 [0]，
    [ev_SS] 的类型中是 [S (S n)]。因此，每个构造子的类型都必须
    （在冒号之后）显式指定，且都必须是某个自然数 [n] 对应的
    [ev n] 形式。

    相反，回忆 [list] 的定义：

    Inductive list (X:Type) : Type :=
      | nil
      | cons (x : X) (l : list X).

    或等价但类型更显式的：

    Inductive list (X:Type) : Type :=
      | nil                       : list X
      | cons (x : X) (l : list X) : list X.

    它以【全局的方式】在冒号【左侧】引入了参数 [X]，
    迫使 [nil] 和 [cons] 的结果为同一个类型（[list X]）。
    若在定义 [ev] 时将 [nat] 置于冒号左侧，就会得到如下错误： *)

Fail Inductive wrong_ev (n : nat) : Prop :=
  | wrong_ev_0 : wrong_ev 0
  | wrong_ev_SS (H: wrong_ev n) : wrong_ev (S (S n)).
(* ===> Error: Last occurrence of "[wrong_ev]" must have "[n]" as 1st
        argument in "[wrong_ev 0]". *)

(** 在 [Inductive] 定义中，类型构造子冒号左侧的参数称为
    【形参|Parameter】，而右侧的参数称为【索引|Index】或
    【注解|Annotation】。

    例如，在 [Inductive list (X : Type) := ...] 中，[X] 是形参；
    而在 [Inductive ev : nat -> Prop := ...] 中，未命名的 [nat]
    参数是索引。 *)

(** 我们可以将 [ev] 的归纳定义视为定义了一个 Rocq 性质
    [ev : nat -> Prop]，以及两个【证据构造子|Evidence Constructor】： *)

Check ev_0 : ev 0.
Check ev_SS : forall (n : nat), ev n -> ev (S (S n)).

(** 事实上，Rocq 也接受如下 [ev] 的等价定义： *)

Module EvPlayground.

Inductive ev : nat -> Prop :=
  | ev_0  : ev 0
  | ev_SS : forall (n : nat), ev n -> ev (S (S n)).

End EvPlayground.

(** 这些证据构造子可看作「偶数性的原始证据」，以后可以像已证定理一样使用。
    具体说，可以把 Rocq 的 [apply] 策略与构造子名称搭配，
    得到特定数字的 [ev] 证据…… *)

Theorem ev_4 : ev 4.
Proof. apply ev_SS. apply ev_SS. apply ev_0. Qed.

(** ……或者，我们也可以使用函数应用语法来组合多个构造子： *)

Theorem ev_4' : ev 4.
Proof. apply (ev_SS 2 (ev_SS 0 ev_0)). Qed.

(** 用这种方式，我们也可以证明假设中涉及 [ev] 的定理。 *)

Theorem ev_plus4 : forall n, ev n -> ev (4 + n).
Proof.
  intros n. simpl. intros Hn.  apply ev_SS. apply ev_SS. apply Hn.
Qed.

(** **** 练习： 1 star，标准 (ev_double) *)
Theorem ev_double : forall n,
  ev (double n).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 为排列构造证据 *)

(** 类似地，我们可以应用证据构造子来获得 [Perm3 [1;2;3] [3;2;1]]
    的证据： *)

Lemma Perm3_rev : Perm3 [1;2;3] [3;2;1].
Proof.
  apply perm3_trans with (l2:=[2;3;1]).
  - apply perm3_trans with (l2:=[2;1;3]).
    + apply perm3_swap12.
    + apply perm3_swap23.
  - apply perm3_swap12.
Qed.

(** 同样，我们也可以等价地使用函数应用语法来组合多个构造子。
    （注意，只要从语境中能看清楚，Rocq 的类型检查器不仅能推断类型，
    还能推断出自然数和列表。） *)

Lemma Perm3_rev' : Perm3 [1;2;3] [3;2;1].
Proof.
  apply (perm3_trans _ [2;3;1] _
          (perm3_trans _ [2;1;3] _
            (perm3_swap12 _ _ _)
            (perm3_swap23 _ _ _))
          (perm3_swap12 _ _ _)).
Qed.

(** 因此，我们上面画出的非形式化推导树与形式化过程中的实际情况
    相差并不遥远。形式化地说，我们使用证据构造子来构造
    【证据树|Evidence Trees】，这与我们使用 nat、list、二叉树等
    数据类型的构造子构造的有限树类似。 *)

(** **** 练习： 1 star，标准 (Perm3) *)
Lemma Perm3_ex1 : Perm3 [1;2;3] [2;3;1].
Proof.
  (* 在这里填写 *) Admitted.

Lemma Perm3_refl : forall (X : Type) (a b c : X),
  Perm3 [a;b;c] [a;b;c].
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 在证明中使用证据 *)

(** 除了【构造|Constructing】某个数为偶数的证据外，我们也可以
    【解构|Destruct】这类证据，推敲它可能是怎样构造出来的。

    用 [Inductive] 定义 [ev]，不仅告诉 Rocq 构造子 [ev_0]
    与 [ev_SS] 是构造某个数为 [ev] 的证据的合法方式，
    还告诉它这两个构造子是仅有的方式。 *)

(** 换句话说，若有人给我们命题 [ev n] 的证据 [E]，则 [E]
    必是以下两种之一：

      - [E = ev_0] 且 [n = O]，或
      - [E = ev_SS n' E'] 且 [n = S (S n')]，其中 [E'] 是
        [ev n'] 的证据。 *)

(** 这暗示着，分析形如 [ev n] 的假设应当是可行的，正如我们
    分析归纳定义的数据结构那样；特别地，应当可以对这类证据进行
    【分类讨论|Case Analysis】，或者对它做归纳。下面用几个示例
    说明这在实践中意味着什么。 *)

(* ================================================================= *)
(** ** 解构与反演证据 *)

(** 假设我们正在证明某个涉及数 [n] 的事实，并且已知 [ev n]
    作为假设。我们已经知道如何用 [destruct] 或 [induction] 对 [n]
    进行分类讨论，分别为 [n = O] 的情况和某个 [n'] 使得 [n = S n']
    的情况生成独立的子目标。但对于某些证明，我们可能转而希望
    【直接|Directly】分析 [ev n] 的证据。

    作为这类证明的工具，我们可以用 [destruct] 形式化上面给出的
    关于 [ev n] 证据的直观刻画。 *)

Lemma ev_inversion : forall (n : nat),
    ev n ->
    (n = 0) \/ (exists n', n = S (S n') /\ ev n').
Proof.
  intros n E.  destruct E as [ | n' E'] eqn:EE.
  - (* E = ev_0 : ev 0 *)
    left. reflexivity.
  - (* E = ev_SS n' E' : ev (S (S n')) *)
    right. exists n'. split. reflexivity. apply E'.
Qed.

(** 这类事实常叫【反演引理|Inversion Lemma】：它们让我们能「反演」
    给定信息，从而论证它可能被导出的所有方式。

    这里证明 [ev n] 有两种方式，反演引理把这一点说得很明确。 *)

(** **** 练习： 1 star，标准 (le_inversion)

    让我们为 [le] 证明一个类似的反演引理。 *)
Lemma le_inversion : forall (n m : nat),
  le n m ->
  (n = m) \/ (exists m', m = S m' /\ le n m').
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们可以利用上面证明的反演引理来帮助组织证明： *)

Theorem evSS_ev : forall n, ev (S (S n)) -> ev n.
Proof.
  intros n E. apply ev_inversion in E. destruct E as [H0|H1].
  - discriminate H0.
  - destruct H1 as [n' [Hnn' E']]. injection Hnn' as Hnn'.
    rewrite Hnn'. apply E'.
Qed.

(** 注意反演引理如何产生两个子目标，它们分别对应证明 [ev] 的
    两种方式。第一个子目标是一个矛盾，可用 [discriminate] 消除。
    第二个子目标则用到了 [injection] 和 [rewrite]。

    Rocq 提供了便捷的 [inversion] 策略。它把这一常见模式抽出来，
    免去为每个 [Inductive] 定义都显式陈述并证明反演引理的麻烦。

    这里 [inversion] 能检测出：(1) [n = 0] 的第一种情况不适用；
    (2) [ev_SS] 情况中的 [n'] 必须与 [n] 相同。它还有与 [destruct]
    类似的 [as] 注解，让我们自己指定名字，而非由 Rocq 来选。 *)

Theorem evSS_ev' : forall n,
  ev (S (S n)) -> ev n.
Proof.
  intros n E.  inversion E as [| n' E' Hnn'].
  (* 现在我们处于 [E = ev_SS n' E'] 的情况。 *)
  apply E'.
Qed.

(** [inversion] 策略能把【爆炸原理|Principle Of Explosion】用于
    涉及归纳定义性质的「显然矛盾」假设。用我们的反演引理做这件事
    则要多费些工夫。对比： *)

Theorem one_not_even : ~ ev 1.
Proof.
  intros H. apply ev_inversion in H.  destruct H as [ | [m [Hm _]]].
  - discriminate H.
  - discriminate Hm.
Qed.

Theorem one_not_even' : ~ ev 1.
Proof. intros H. inversion H. Qed.

(** **** 练习： 1 star，标准 (inversion_practice)

    用 [inversion] 证明以下结果。（作为额外练习，你也可以用反演
    引理来证明它。） *)

Theorem SSSSev__even : forall n,
  ev (S (S (S (S n)))) -> ev n.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (ev5_nonsense)

    用 [inversion] 证明以下结果。 *)

Theorem ev5_nonsense :
  ev 5 -> 2 + 2 = 9.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** [inversion] 策略做了相当多的工作。例如，当应用于等式假设时，
    它同时完成了 [discriminate] 和 [injection] 的工作。此外，它还执行
    了 [injection] 情况下通常必需的 [intros] 和 [rewrite]。它也可以用于
    分析任意归纳定义命题的证据，而不仅限于等式。作为示例，我们将用它
    重新证明 [Tactics] 章中的一些定理。（这里我们有点偷懒，省略
    了 [inversion] 的 [as] 子句，让 Rocq 为引入的变量和假设选择名称。） *)

Theorem inversion_ex1 : forall (n m o : nat),
  [n; m] = [o; o] -> [n] = [m].
Proof.
  intros n m o H. inversion H. reflexivity. Qed.

Theorem inversion_ex2 : forall (n : nat),
  S n = O -> 2 + 2 = 5.
Proof.
  intros n contra. inversion contra. Qed.

(** [inversion] 一般按如下方式工作。
      - 假设名字 [H] 指向当前语境中的假设 [P]，其中 [P] 由 [Inductive]
        声明定义。
      - 然后，对 [P] 的每个构造子，[inversion H] 生成一个子目标，其中
        [H] 已被替换为该构造子可用于证明 [P] 的具体条件。
      - 其中一些子目标会自相矛盾；[inversion] 将它们丢弃。
      - 留下的子目标代表了确立原目标所必须证明的情况。对于这些情况，
        [inversion] 把必须成立的所有等式加入证明语境，这些等式关乎
        给 [P] 的实参，例如 [evSS_ev] 证明中的 [n' = n]。 *)

(** 有了上面的 [ev_double] 练习，就容易表明新的偶数性概念
    为先前两个概念所蕴含（由 [Logic] 的 [even_bool_prop]，
    已知那两个概念彼此等价）。要表明三者一致，只需下面的引理。 *)

Lemma ev_Even_firsttry : forall n,
  ev n -> Even n.
Proof.
  (* 已在课上完成 *) unfold Even. intros n E.

(** 我们先用 [div2 n] 实例化这个存在量词： *)

  exists (div2 n).
(** 现在剩下要证的是 [n = double (div2 n)]，已知 [E : ev n]。
    我们可以尝试对 [n] 做分类讨论或归纳。但由于 [ev] 出现在 [E] 中，
    这一策略似乎不太有希望，因为（如我们之前指出的）归纳假设会谈及
    [n-1]（它并非偶数！）。因此，似乎最好先对证据 [E] 进行
    [inversion]。事实上，第一种情况可以平凡地解决。 *)

  inversion E as [EQ' | n' E' EQ'].
  - (* E = ev_0 *) reflexivity.

  - (* E = ev_SS n' E' *)
    simpl. f_equal. f_equal.
(** 不幸的是，第二种情况更难。我们需要证明 [n' = double (div2 n')]，
    但这是我们之前尝试证明的关于 [double] 与 [div2] 的事实的另一实例，
    只不过用 [n'] 替代了 [n]。

    我们确实有证据 [E' : ev n']，但缺少与该证据对应的归纳假设。
    所以我们卡住了！ *)
Abort.

(* ================================================================= *)
(** ** 对证据进行归纳 *)

(** 若这段情节听起来熟悉，那并非巧合：在 [Induction] 中，
    我们曾试图用分类讨论来证明那些其实需要归纳的结果，
    当时也遇到过类似的问题。这一次，答案又是……归纳！ *)

(** [induction] 作用于证据时的行为与作用于数据时相同：Rocq 会
    为每个可能用于构造该证据的构造子各生成一个子目标，同时为所讨论
    性质的每个递归出现提供一个归纳假设。

    要证 [n] 的某个性质对所有偶数（即满足 [ev n] 的那些数）成立，
    可对 [ev n] 用归纳。这要求证两件事，分别对应 [ev n] 的两种构造。
    若由 [ev_0] 构造，则 [n=0]，该性质必须对 [0] 成立。
    若由 [ev_SS] 构造，则证据形如 [ev_SS n' E']，其中 [n = S (S n')]，
    而 [E'] 是 [ev n'] 的证据。此时归纳假设表明：我们要证的性质对 [n'] 成立。 *)

(** 让我们再试着证明那个引理： *)

Lemma ev_Even : forall n,
  ev n -> Even n.
Proof.
  unfold Even. intros n E. exists (div2 n).
  induction E as [|n' E' IH].
  - (* E = ev_0 *)
    reflexivity.
  - (* E = ev_SS n' E',  with IH : n' = double (div2 n') *)
    simpl. f_equal. f_equal. apply IH.
Qed.

(** 这里我们可以看到，Rocq 产生了一个对应于 [E'] 的 [IH]，
    也就是 [ev] 自身定义中唯一的递归出现。由于 [E'] 提到了 [n']，
    归纳假设谈的便是 [n']，而非 [n] 或其他数。 *)

(** 第二个与第三个偶数性定义之间的等价性现在随之可得。 *)

Theorem ev_Even_iff : forall n,
  ev n <-> Even n.
Proof.
  intros n. split.
  - (* -> *) apply ev_Even.
  - (* <- *) unfold Even. intros [k Hk]. rewrite Hk. apply ev_double.
Qed.

(** 后续各章会看到：对证据归纳是许多领域反复出现的技术，
    在形式化编程语言语义时尤其如此。 *)

(** 下面的练习提供了这一技术的更简单示例，帮助你熟悉它。 *)

(** **** 练习： 2 stars，标准 (ev_sum) *)
Theorem ev_sum : forall n m, ev n -> ev m -> ev (n + m).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级，特别有用 (ev_ev__ev) *)
Theorem ev_ev__ev : forall n m,
  ev (n+m) -> ev n -> ev m.
  (* 提示：这里你可以尝试对两份证据之一进行归纳。
      若其中一个不行，就试另一个。 *)
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (ev_plus_plus)

    本练习无需归纳或分类讨论即可完成。
    不过，你需要一个巧妙的断言和一些繁琐的重写。
    提示：[(n+m) + (n+p)] 是偶数吗？ *)

Theorem ev_plus_plus : forall n m p,
  ev (n+m) -> ev (n+p) -> ev (m+p).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 多个归纳假设 *)

(** 回顾关系的自反、传递闭包的定义： *)

Module clos_refl_trans_remainder.
Inductive clos_refl_trans {X: Type} (R: X->X->Prop) : X->X->Prop :=
  | rt_step (x y : X) :
      R x y ->
      clos_refl_trans R x y
  | rt_refl (x : X) :
      clos_refl_trans R x x
  | rt_trans (x y z : X) :
      clos_refl_trans R x y ->
      clos_refl_trans R y z ->
      clos_refl_trans R x z.
End clos_refl_trans_remainder.

(** 若类型 [X] 上的关系细化了恒等关系，也就是说，若 [R x y]
    蕴含 [x = y]，就说它是【对角的|Diagonal】。 *)

Definition isDiagonal {X : Type} (R: X -> X -> Prop) :=
  forall x y, R x y -> x = y.

(** 现在考虑下面关于对角关系的引理： *)

Lemma closure_of_diagonal_is_diagonal: forall X (R: X -> X -> Prop),
  isDiagonal R ->
  isDiagonal (clos_refl_trans R).
Proof.
  intros X R IsDiag x y H.
  induction H as [ x y H | x | x y z H IH H' IH' ].
  (* 前两种情况如你所料…… *)
  - specialize (IsDiag x y H). rewrite -> IsDiag. reflexivity.
  - reflexivity.
  - (* ……但这里发生了有趣的事情：有两个归纳假设，[IH] 和 [IH']！
       仔细想想这并不奇怪：我们处于 [srt_trans] 情况，它有两个递归
       成分，[H] 关联 [x] 与 [y]，[H'] 关联 [y] 与 [z]。因此我们
       可能需要（实际上也确实需要）针对 [H] 的一个归纳假设和针对
       [H'] 的另一个，在这里它们分别叫做 [IH] 和 [IH']。一般而言，
       Rocq 总会为被归纳类型的每个递归构造子各生成一个归纳假设。 *)
   rewrite -> IH, <- IH'. reflexivity.
Qed.

(** **** 练习： 4 stars，高级，可选 (ev'_ev)

    一般而言，归纳地定义一个性质可能有多种方式。例如，下面是 [ev]
    的一个（略显刻意的）替代定义： *)

Inductive ev' : nat -> Prop :=
  | ev'_0 : ev' 0
  | ev'_2 : ev' 2
  | ev'_sum n m (Hn : ev' n) (Hm : ev' m) : ev' (n + m).

(** 证明这个定义与旧定义逻辑等价。为简化证明，请使用（[Logic]
    章中的）把定理应用于实参的技术，并注意同一技术也适用于归纳定义
    命题的构造子。 *)

Theorem ev'_ev : forall n, ev' n <-> ev n.
Proof.
 (* 在这里填写 *) Admitted.
(** [] *)

(** 我们可以对 [Perm3] 关系做类似的归纳证明，我们之前如下定义了它： *)

Module Perm3Reminder.

Inductive Perm3 {X : Type} : list X -> list X -> Prop :=
  | perm3_swap12 (a b c : X) :
      Perm3 [a;b;c] [b;a;c]
  | perm3_swap23 (a b c : X) :
      Perm3 [a;b;c] [a;c;b]
  | perm3_trans (l1 l2 l3 : list X) :
      Perm3 l1 l2 -> Perm3 l2 l3 -> Perm3 l1 l3.

End Perm3Reminder.

Lemma Perm3_symm : forall (X : Type) (l1 l2 : list X),
  Perm3 l1 l2 -> Perm3 l2 l1.
Proof.
  intros X l1 l2 E.
  induction E as [a b c | a b c | l1 l2 l3 E12 IH12 E23 IH23].
  - apply perm3_swap12.
  - apply perm3_swap23.
  - apply (perm3_trans _ l2 _).
    * apply IH23.
    * apply IH12.
Qed.

(** **** 练习： 2 stars，标准 (Perm3_In) *)
Lemma Perm3_In : forall (X : Type) (x : X) (l1 l2 : list X),
    Perm3 l1 l2 -> In x l1 -> In x l2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准，可选 (Perm3_NotIn) *)
Lemma Perm3_NotIn : forall (X : Type) (x : X) (l1 l2 : list X),
    Perm3 l1 l2 -> ~In x l1 -> ~In x l2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (NotPerm3)

    要证明某物并非排列是相当棘手的。上面的一些引理，如
    [Perm3_In]，对此可能有用。 *)
Example Perm3_example2 : ~ Perm3 [1;2;3] [1;2;4].
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 用归纳关系练习 *)

(** 一个以数为参数的命题（如 [ev]）可以看作一种
    【性质|Property】，即它定义了 [nat] 的一个子集：那些使命题
    可证的数。同样地，双参数命题可以看作一种【关系|Relation】，
    即它定义了一组使命题可证的数对。 *)

Module Playground.

(** 与性质一样，关系也可以归纳地定义。一个有用的示例是数上的
    「小于等于」关系，我们上面已简要见过。 *)

Inductive le : nat -> nat -> Prop :=
  | le_n (n : nat)                : le n n
  | le_S (n m : nat) (H : le n m) : le n (S m).

Notation "n <= m" := (le n m).

(** （这次我们把定义写得略有不同：给构造子的实参加了显式
    名字，并把它们移到冒号的左边。） *)

(** 借助构造子 [le_n] 和 [le_S] 证明关于 [<=] 的事实，其模式与
    上面 [ev] 等性质的证明相同。我们可以 [apply] 构造子来证明 [<=]
    目标（例如表明 [3<=3] 或 [3<=6]），也可以使用 [inversion] 等策略
    从语境中的 [<=] 假设提取信息（例如证明 [(2 <= 1) -> 2+2=5]。） *)

(** 下面是对该定义的一些【健全性检查|Sanity Check】。（注意：尽管它们与前几讲中
    为测试函数给出的简单「单元测试」同类，我们仍必须显式构造其证明：
    [simpl] 和 [reflexivity] 都不管用，因为这些证明并非只是简化
    计算。） *)

Theorem test_le1 :
  3 <= 3.
Proof.
  (* 已在课上完成 *)
  apply le_n.  Qed.

Theorem test_le2 :
  3 <= 6.
Proof.
  (* 已在课上完成 *)
  apply le_S. apply le_S. apply le_S. apply le_n.  Qed.

Theorem test_le3 :
  (2 <= 1) -> 2 + 2 = 5.
Proof.
  (* 已在课上完成 *)
  intros H. inversion H. inversion H2.  Qed.

(** 「严格小于」关系 [n < m] 现在可以用 [le] 来定义。 *)

Definition lt (n m : nat) := le (S n) m.

Notation "n < m" := (lt n m).

(** [>=] 运算用 [<=] 来定义。 *)

Definition ge (m n : nat) : Prop := le n m.
Notation "m >= n" := (ge m n).

End Playground.

(** 由 [le] 的定义，我们可以勾勒出 [destruct]、[inversion] 和
    [induction] 作用于假设 [H]（它给出形如 [le e1 e2] 的证据）时的行为。
    对 [H] 做 [destruct] 会生成两种情况。第一种情况中 [e1 = e2]，
    它会在目标和语境中把 [e2] 的出现替换为 [e1]。第二种情况中
    [e2 = S n']，其中某个 [n'] 满足 [le e1 n']，它会把 [e2] 的出现
    替换为 [S n']。对 [H] 做 [inversion] 会去掉不可能的情况，并把
    生成的等式加入语境以供后续使用。对 [H] 做 [induction] 则会在
    第二种情况下加入归纳假设：[e2] 被替换为 [n'] 时目标成立。 *)

(** 下面是若干关于 [<=] 和 [<] 关系的事实，课程后面会用到。
    这些证明是很好的练习题。 *)

(** **** 练习： 3 stars，标准，特别有用 (le_facts) *)
Lemma le_trans : forall m n o, m <= n -> n <= o -> m <= o.
Proof.
  (* 在这里填写 *) Admitted.

Theorem O_le_n : forall n,
  0 <= n.
Proof.
  (* 在这里填写 *) Admitted.

Theorem n_le_m__Sn_le_Sm : forall n m,
  n <= m -> S n <= S m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem Sn_le_Sm__n_le_m : forall n m,
  S n <= S m -> n <= m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem le_plus_l : forall a b,
  a <= a + b.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (plus_le_facts1) *)

Theorem plus_le : forall n1 n2 m,
  n1 + n2 <= m ->
  n1 <= m /\ n2 <= m.
Proof.
 (* 在这里填写 *) Admitted.

Theorem plus_le_cases : forall n m p q,
  n + m <= p + q -> n <= p \/ m <= q.
  (** 提示：对 [n] 作归纳或许是最容易的证法。 *)
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (plus_le_facts2) *)

Theorem plus_le_compat_l : forall n m p,
  n <= m ->
  p + n <= p + m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem plus_le_compat_r : forall n m p,
  n <= m ->
  n + p <= m + p.
Proof.
  (* 在这里填写 *) Admitted.

Theorem le_plus_trans : forall n m p,
  n <= m ->
  n <= m + p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (lt_facts) *)
Theorem lt_ge_cases : forall n m,
  n < m \/ n >= m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem n_lt_m__n_le_m : forall n m,
  n < m ->
  n <= m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem plus_lt : forall n1 n2 m,
  n1 + n2 < m ->
  n1 < m /\ n2 < m.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准，可选 (leb_le) *)
Theorem leb_sound : forall n m,
  n <=? m = true -> n <= m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem leb_complete : forall n m,
  n <= m ->
  n <=? m = true.
Proof.
  (* 在这里填写 *) Admitted.

(** 提示：接下来两个无需使用 [induction] 也能轻易证明。 *)

Theorem leb_iff : forall n m,
  n <=? m = true <-> n <= m.
Proof.
  (* 在这里填写 *) Admitted.

Theorem leb_true_trans : forall n m o,
  n <=? m = true -> m <=? o = true -> n <=? o = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

Module R.

(** **** 练习： 3 stars，高级，特别有用 (R_provability)

    我们可以用与二元关系完全相同的方式定义三元关系、四元关系等。
    例如，考虑数上的如下三元关系： *)

Inductive R : nat -> nat -> nat -> Prop :=
  | c1                                     : R 0     0     0
  | c2 m n o (H : R m     n     o        ) : R (S m) n     (S o)
  | c3 m n o (H : R m     n     o        ) : R m     (S n) (S o)
  | c4 m n o (H : R (S m) (S n) (S (S o))) : R m     n     o
  | c5 m n o (H : R m     n     o        ) : R n     m     o.

(** - 下列命题哪些是可证的？
      - [R 1 1 2]
      - [R 2 2 6]

    - 若从 [R] 的定义中去掉构造子 [c5]，可证命题的集合会改变吗？
      简要（一句话）解释你的答案。

    - 若从 [R] 的定义中去掉构造子 [c4]，可证命题的集合会改变吗？
      简要（一句话）解释你的答案。 *)

(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_R_provability : option (nat*string) := None.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (R_fact)

    上面的关系 [R] 实际上编码了一个熟悉的函数。
    弄清它是哪个函数；然后在 Rocq 中陈述并证明这个等价性。 *)

Definition fR : nat -> nat -> nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Theorem R_equiv_fR : forall m n o, R m n o <-> fR m n = o.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

End R.

(** **** 练习： 4 stars，高级 (subsequence)

    若第一个列表的所有元素都以相同顺序出现在第二个列表中（其间
    可能夹有额外元素），则称第一个列表是第二个列表的
    【子序列|Subsequence】。例如，

      [1;2;3]

    是下列每个列表的子序列：

      [1;2;3]
      [1;1;1;2;2;3]
      [1;2;7;3]
      [5;6;1;9;9;2;7;3;8]

    但不是下列任何列表的子序列：

      [1;2]
      [1;3]
      [5;6;2;1;7;3;8].

    - 在 [list nat] 上定义一个归纳命题 [subseq]，刻画何为子序列。
      正确的做法有多种。你应确保你的定义在上面所有正例和反例上
      都表现正确，但无需形式化地证明这一点。

    - 证明 [subseq_refl]：子序列是自反的，即任何列表是其自身的
      子序列。

    - 证明 [subseq_app]：对任意列表 [l1]、[l2] 和 [l3]，若 [l1]
      是 [l2] 的子序列，则 [l1] 也是 [l2 ++ l3] 的子序列。

    - （更难）证明 [subseq_trans]：子序列是传递的，即若 [l1] 是
      [l2] 的子序列且 [l2] 是 [l3] 的子序列，则 [l1] 是 [l3] 的
      子序列。 *)

Inductive subseq : list nat -> list nat -> Prop :=
(* 在这里填写 *)
.

Theorem subseq_refl : forall (l : list nat), subseq l l.
Proof.
  (* 在这里填写 *) Admitted.

Theorem subseq_app : forall (l1 l2 l3 : list nat),
  subseq l1 l2 ->
  subseq l1 (l2 ++ l3).
Proof.
  (* 在这里填写 *) Admitted.

Theorem subseq_trans : forall (l1 l2 l3 : list nat),
  subseq l1 l2 ->
  subseq l2 l3 ->
  subseq l1 l3.
Proof.
  (* 提示：注意对什么做归纳，以及还有哪些东西需要泛化…… *)
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (R_provability2)

    假设我们给 Rocq 如下定义：

    Inductive R : nat -> list nat -> Prop :=
      | c1                    : R 0     []
      | c2 n l (H: R n     l) : R (S n) (n :: l)
      | c3 n l (H: R (S n) l) : R n     l.

    下列命题哪些是可证的？

    - [R 2 [1;0]]
    - [R 1 [1;2;1;0]]
    - [R 6 [3;2;1;0]]  *)

(* 在这里填写

    [] *)

(** **** 练习： 2 stars，标准，可选 (total_relation)

    定义一个归纳二元关系 [total_relation]，它对每一对自然数都
    成立。 *)

Inductive total_relation : nat -> nat -> Prop :=
  (* 在这里填写 *)
.

Theorem total_relation_is_total : forall n m, total_relation n m.
  Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (empty_relation)

    定义一个数上的归纳二元关系 [empty_relation]，它永不成立。 *)

Inductive empty_relation : nat -> nat -> Prop :=
  (* 在这里填写 *)
.

Theorem empty_relation_is_empty : forall n m, ~ empty_relation n m.
  Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 案例研究：正则表达式 *)

(** 上面的许多示例都很简单，就 [ev] 这一性质而言甚至有些刻意。
    为了更好地体会归纳定义命题的威力，下面展示如何用它们为
    计算机科学中的一个经典概念建模：【正则表达式|Regular Expressions】。 *)

(* ================================================================= *)
(** ** 定义 *)

(** 正则表达式是描述字符串集合的一种自然语言。其语法定义如下： *)

Inductive reg_exp (T : Type) : Type :=
  | EmptySet
  | EmptyStr
  | Char (t : T)
  | App (r1 r2 : reg_exp T)
  | Union (r1 r2 : reg_exp T)
  | Star (r : reg_exp T).

Arguments EmptySet {T}.
Arguments EmptyStr {T}.
Arguments Char {T} _.
Arguments App {T} _ _.
Arguments Union {T} _ _.
Arguments Star {T} _.

(** 注意这个定义是【多态的|Polymorphic】：[reg_exp T] 中的正则
    表达式描述的是字符取自 [T] 的字符串，而在本练习中，我们
    把这类字符串表示为元素取自 [T] 的【列表|List】。 *)

(** （技术性旁注：我们与标准做法略有出入，不要求类型 [T] 有限。
    这会得到一套略有不同的正则表达式理论，但就当前目的而言，
    这一差异并不重要。） *)

(** 我们通过定义正则表达式在何时【匹配|Match】某个字符串，把
    正则表达式与字符串联系起来。

    非形式化地表述如下：

      - 正则表达式 [EmptySet] 不匹配任何字符串。

      - [EmptyStr] 匹配空字符串 [[]]。

      - [Char x] 匹配单字符字符串 [[x]]。

      - 若 [re1] 匹配 [s1]，且 [re2] 匹配 [s2]，
        则 [App re1 re2] 匹配 [s1 ++ s2]。

      - 若 [re1] 和 [re2] 中至少有一个匹配 [s]，
        则 [Union re1 re2] 匹配 [s]。

      - 最后，若我们能把某个字符串 [s] 写成一串字符串的连接
        [s = s_1 ++ ... ++ s_k]，且表达式 [re] 匹配其中每一个
        字符串 [s_i]，则 [Star re] 匹配 [s]。

        特别地，这串字符串可以为空，所以无论 [re] 是什么，
        [Star re] 总是匹配空字符串 [[]]。 *)

(** 我们可以很容易地把这一直觉翻译成一组规则，其中用
    [s =~ re] 表示 [re] 匹配 [s]：

                        -------------- (MEmpty)
                        [] =~ EmptyStr

                        --------------- (MChar)
                        [x] =~ (Char x)

                    s1 =~ re1     s2 =~ re2
                  --------------------------- (MApp)
                  (s1 ++ s2) =~ (App re1 re2)

                           s1 =~ re1
                     --------------------- (MUnionL)
                     s1 =~ (Union re1 re2)

                           s2 =~ re2
                     --------------------- (MUnionR)
                     s2 =~ (Union re1 re2)

                        --------------- (MStar0)
                        [] =~ (Star re)

                           s1 =~ re
                        s2 =~ (Star re)
                    ----------------------- (MStarApp)
                    (s1 ++ s2) =~ (Star re)
*)

(** 这直接对应于下面的 [Inductive] 定义。我们用记号 [s =~ re]
    代替 [exp_match s re]。（在定义 [Inductive] 之前先「预留」该记号，
    我们便能在定义中使用它。） *)

Reserved Notation "s =~ re" (at level 80).

Inductive exp_match {T} : list T -> reg_exp T -> Prop :=
  | MEmpty : [] =~ EmptyStr
  | MChar x : [x] =~ (Char x)
  | MApp s1 re1 s2 re2
             (H1 : s1 =~ re1)
             (H2 : s2 =~ re2)
           : (s1 ++ s2) =~ (App re1 re2)
  | MUnionL s1 re1 re2
                (H1 : s1 =~ re1)
              : s1 =~ (Union re1 re2)
  | MUnionR s2 re1 re2
                (H2 : s2 =~ re2)
              : s2 =~ (Union re1 re2)
  | MStar0 re : [] =~ (Star re)
  | MStarApp s1 s2 re
                 (H1 : s1 =~ re)
                 (H2 : s2 =~ (Star re))
               : (s1 ++ s2) =~ (Star re)

  where "s =~ re" := (exp_match s re).

(** 注意这些规则与本节开头给出的直觉并不完全相同。首先，
    我们不需要显式包含一条说明没有字符串被 [EmptySet] 匹配的规则；
    事实上，归纳定义的语法甚至不【允许】我们给出这样的「否定规则」。
    我们只是恰好没有包含任何会让 [EmptySet] 匹配某个字符串的规则。

    其次，我们为 [Union] 和 [Star] 给出的直觉各自对应两个构造子：
    [MUnionL] / [MUnionR]，以及 [MStar0] / [MStarApp]。结果在逻辑上
    等价于原来的直觉，但在 Rocq 中更便于使用：[exp_match] 的递归出现
    被作为构造子的直接实参给出，因此更容易对证据做归纳。
    （下面的 [exp_match_ex1] 和 [exp_match_ex2] 练习要求你证明：
    归纳声明中给出的构造子，与更字面地转写上述直觉会得到的构造子，
    确实等价。）

    下面用几个示例来说明这些规则。 *)

(* ================================================================= *)
(** ** 示例 *)

Example reg_exp_ex1 : [1] =~ Char 1.
Proof.
  apply MChar.
Qed.

Example reg_exp_ex2 : [1; 2] =~ App (Char 1) (Char 2).
Proof.
  apply (MApp [1]).
  - apply MChar.
  - apply MChar.
Qed.

(** （注意最后一个示例是如何把 [MApp] 直接应用于字符串 [[1]] 的。
    由于目标中写的是 [[1; 2]] 而非 [[1] ++ [2]]，Rocq 自己无法
    想出该如何拆分这个字符串。）

    使用 [inversion]，我们还能证明某些字符串【不】匹配某个
    正则表达式： *)

Example reg_exp_ex3 : ~ ([1; 2] =~ Char 1).
Proof.
  intros H. inversion H.
Qed.

(** 我们可以定义辅助函数，以便书写正则表达式。[reg_exp_of_list] 函数
    构造的正则表达式恰好匹配它作为实参收到的那个字符串： *)

Fixpoint reg_exp_of_list {T} (l : list T) :=
  match l with
  | [] => EmptyStr
  | x :: l' => App (Char x) (reg_exp_of_list l')
  end.

Example reg_exp_ex4 : [1; 2; 3] =~ reg_exp_of_list [1; 2; 3].
Proof.
  simpl. apply (MApp [1]).
  { apply MChar. }
  apply (MApp [2]).
  { apply MChar. }
  apply (MApp [3]).
  { apply MChar. }
  apply MEmpty.
Qed.

(** 我们也可以证明关于 [exp_match] 的一般事实。例如，
    下面的引理表明，被 [re] 匹配的每个字符串 [s] 也被
    [Star re] 匹配。 *)

Lemma MStar1 :
  forall T s (re : reg_exp T) ,
    s =~ re ->
    s =~ Star re.
Proof.
  intros T s re H.
  rewrite <- (app_nil_r _ s).
  apply MStarApp.
  - apply H.
  - apply MStar0.
Qed.

(** （注意使用 [app_nil_r] 把定理目标改成恰好 [MStarApp]
    所期望的形状。） *)

(** **** 练习： 3 stars，标准 (exp_match_ex1)

    下面的引理表明，本章开头给出的关于匹配的直觉可以从形式化的
    归纳定义推出。 *)

Lemma EmptySet_is_empty : forall T (s : list T),
  ~ (s =~ EmptySet).
Proof.
  (* 在这里填写 *) Admitted.

Lemma MUnion' : forall T (s : list T) (re1 re2 : reg_exp T),
  s =~ re1 \/ s =~ re2 ->
  s =~ Union re1 re2.
Proof.
  (* 在这里填写 *) Admitted.

(** 下一个引理借助 [Poly] 章的 [fold] 函数来表述：若
    [ss : list (list T)] 表示一串字符串 [s1, ..., sn]，则
    [fold app ss []] 是把它们全部连接在一起的结果。 *)

Lemma MStar' : forall T (ss : list (list T)) (re : reg_exp T),
  (forall s, In s ss -> s =~ re) ->
  fold app ss [] =~ Star re.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (EmptyStr_not_needed)

    事实上，[EmptyStr] 构造子并非必需：匹配空字符串的正则表达式
   也可以由 [Star] 和 [EmptySet] 定义： *)
Definition EmptyStr' {T:Type} := @Star T (EmptySet).

(** 请陈述并证明：[EmptyStr'] 这个定义所匹配的字符串，与 [EmptyStr]
   构造子所匹配的字符串完全相同。 *)

(* 在这里填写

    [] *)

(** 既然 [exp_match] 的定义具有递归结构，我们或许会预期：
    涉及正则表达式的证明常常需要对证据做归纳。 *)

(** 例如，假设要证明下面这个直观事实（它在我们这个简单设定中成立）：
    若字符串 [s] 被正则表达式 [re] 匹配，
    则 [s] 的所有元素必定作为字符字面量出现在 [re] 的某处。

    要把它表述成定理，先定义一个函数 [re_chars]，列出正则表达式中
    出现的所有字符： *)

Fixpoint re_chars {T} (re : reg_exp T) : list T :=
  match re with
  | EmptySet => []
  | EmptyStr => []
  | Char x => [x]
  | App re1 re2 => re_chars re1 ++ re_chars re2
  | Union re1 re2 => re_chars re1 ++ re_chars re2
  | Star re => re_chars re
  end.

(** 现在，主定理： *)

Theorem in_re_match : forall T (s : list T) (re : reg_exp T) (x : T),
  s =~ re ->
  In x s ->
  In x (re_chars re).
Proof.
  intros T s re x Hmatch Hin.
  induction Hmatch
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2].
  (* 已在课上完成 *)
  - (* MEmpty *)
    simpl in Hin. destruct Hin.
  - (* MChar *)
    simpl. simpl in Hin.
    apply Hin.
  - (* MApp *)
    simpl.

(** [MApp] 情况中出现了一件有意思的事。我们得到【两个】归纳假设：
    一个适用于 [x] 出现在 [s1] 中（[s1] 被 [re1] 匹配）的情形，另一个
    适用于 [x] 出现在 [s2] 中（[s2] 被 [re2] 匹配）的情形。 *)

    rewrite In_app_iff in *.
    destruct Hin as [Hin | Hin].
    + (* In x s1 *)
      left. apply (IH1 Hin).
    + (* In x s2 *)
      right. apply (IH2 Hin).
  - (* MUnionL *)
    simpl. rewrite In_app_iff.
    left. apply (IH Hin).
  - (* MUnionR *)
    simpl. rewrite In_app_iff.
    right. apply (IH Hin).
  - (* MStar0 *)
    destruct Hin.
  - (* MStarApp *)
    simpl.

(** 这里又得到两个归纳假设，它们说明了为何需要对 [exp_match] 的证据
    做归纳，而非对正则表达式 [re] 做归纳：后者只会为匹配 [re] 的字符串
    提供归纳假设，这样我们就无法论证 [In x s2] 的情形，因为 [s2]
    只匹配 [Star re]，并不匹配 [re]。 *)

    rewrite In_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    + (* In x s1 *)
      apply (IH1 Hin).
    + (* In x s2 *)
      apply (IH2 Hin).
Qed.

(** **** 练习： 4 stars，标准 (re_not_empty)

    写一个递归函数 [re_not_empty]，测试正则表达式是否匹配某个
    字符串，并证明你的函数是正确的。 *)

Fixpoint re_not_empty {T : Type} (re : reg_exp T) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Lemma re_not_empty_correct : forall T (re : reg_exp T),
  (exists s, s =~ re) <-> re_not_empty re = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** [remember] 策略 *)

(** [induction] 策略有一个可能令人困惑的特点：它会任由你对一个
    不够一般的项做归纳。这样做的后果是丢失信息（很像没有 [eqn:] 子句的
    [destruct] 会做的那样），并让你无法完成证明。示例如下： *)

Lemma star_app: forall T (s1 s2 : list T) (re : reg_exp T),
  s1 =~ Star re ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.
Proof.
  intros T s1 s2 re H1.

(** 现在，仅对 [H1] 做 [inversion]，在递归情形中走不了多远。
    （不妨试试！）所以我们需要做归纳（即对证据做归纳）。下面是
    初次的天真尝试。 *)

  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2].

(** 但现在，尽管得到了七种情况（正如 [exp_match] 的定义所预期），
    我们却从 [H1] 丢失了一条关键信息：[s1] 匹配的是形如 [Star re]
    的表达式。这意味着我们必须为该定义的【所有】七个构造子给出证明，
    尽管除两个（[MStar0] 和 [MStarApp]）之外，其余都是矛盾的。
    对其中少数几个构造子（比如 [MEmpty]），我们仍能让证明通过…… *)

  - (* MEmpty *)
    simpl. intros H. apply H.

(** ……但大多数情况都会卡住。以 [MChar] 为例，我们必须表明

      s2     =~ Char x' ->
      x'::s2 =~ Char x'

    这显然不可能。 *)

  - (* MChar. *) intros H. simpl. (* Stuck... *)
Abort.

(** 问题在于：对 Prop 假设做 [induction] 时，只有假设「完全一般」
    才会正常工作，即其所有实参都只是变量，而非像 [Star re]
    这样更具体的表达式。

    （就此而言，对证据的 [induction] 行为更像没有 [eqn:] 的
    [destruct]，而非 [inversion]。）

    一种可行但笨拙的解决办法是：向引理添加显式的等式假设，
    从而对有问题的表达式做「手动泛化」： *)

Lemma star_app: forall T (s1 s2 : list T) (re re' : reg_exp T),
  re' = Star re ->
  s1 =~ re' ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.

(** 现在可以直接对证据做归纳来继续：第一个假设的实参
    足够一般，因此只要反演语境中的等式 [re' = Star re]，就能
    消解大多数情况。

    这可行，但让引理的陈述有点难看。幸好还有更好的办法…… *)
Abort.

(** 策略 [remember e as x eqn:Eq] 让 Rocq (1) 把表达式 [e] 的
    所有出现替换为变量 [x]，(2) 把等式 [Eq : x = e] 加入语境。
    用它来证明上述结果的方法如下： *)

Lemma star_app: forall T (s1 s2 : list T) (re : reg_exp T),
  s1 =~ Star re ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.
Proof.
  intros T s1 s2 re H1.
  remember (Star re) as re' eqn:Eq.

(** 我们现在有 [Eq : re' = Star re]。 *)

  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2].

(** [Eq] 在大多数情况下是矛盾的，让我们能立即得出结论。 *)

  - (* MEmpty *)  discriminate.
  - (* MChar *)   discriminate.
  - (* MApp *)    discriminate.
  - (* MUnionL *) discriminate.
  - (* MUnionR *) discriminate.

(** 有趣的情况是那些对应于 [Star] 的。 *)

  - (* MStar0 *)
    intros H. apply H.

  - (* MStarApp *)
    intros H1. rewrite <- app_assoc.
    apply MStarApp.
    + apply Hmatch1.
    + apply IH2.
      * apply Eq.
      * apply H1.

(** 注意 [MStarApp] 情况下的归纳假设 [IH2] 提到了一个额外的前提
    [Star re'' = Star re]，它来自 [remember] 生成的等式。 *)
Qed.

(** **** 练习： 4 stars，标准，可选 (exp_match_ex2) *)

(** 下面的 [MStar''] 引理（结合其逆命题，即上面的 [MStar'] 练习）
    表明，我们为 [Star] 给出的 [exp_match] 定义等价于先前给出的
    非形式化定义。 *)

Lemma MStar'' : forall T (s : list T) (re : reg_exp T),
  s =~ Star re ->
  exists ss : list (list T),
    s = fold app ss []
    /\ forall s', In s' ss -> s' =~ re.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 「弱」抽泵引理 *)

(** 在正则表达式理论中，最早真正有趣的定理之一便是所谓的
    【抽泵引理|Pumping Lemma】。非形式化地说，它断言：任何足够长的、
    匹配正则表达式 [re] 的字符串 [s]，都可以通过把 [s] 的某个
    中间部分重复任意多次来「抽泵」，从而得到同样匹配 [re] 的新字符串。
    为简单起见，本练习考虑的定理比自动机理论课程中通常陈述的略弱，
    因此名为 [weak_pumping]。更强的版本见下文。

    开始之前，先要定义什么是「足够长」。由于我们工作在构造性逻辑中，
    实际需要对每个正则表达式 [re] 都能【计算】出一个最小长度，
    以保证字符串 [s]「可抽泵」。 *)

Module Pumping.

Fixpoint pumping_constant {T} (re : reg_exp T) : nat :=
  match re with
  | EmptySet => 1
  | EmptyStr => 1
  | Char _ => 2
  | App re1 re2 =>
      pumping_constant re1 + pumping_constant re2
  | Union re1 re2 =>
      pumping_constant re1 + pumping_constant re2
  | Star r => pumping_constant r
  end.

(** 在证明下面的抽泵引理时，你可能会发现这些关于抽泵常数的
    引理很有用。 *)

Lemma pumping_constant_ge_1 :
  forall T (re : reg_exp T),
    pumping_constant re >= 1.
Proof.
  intros T re. induction re.
  - (* EmptySet *)
    apply le_n.
  - (* EmptyStr *)
    apply le_n.
  - (* Char *)
    apply le_S. apply le_n.
  - (* App *)
    simpl.
    apply le_trans with (n:=pumping_constant re1).
    apply IHre1. apply le_plus_l.
  - (* Union *)
    simpl.
    apply le_trans with (n:=pumping_constant re1).
    apply IHre1. apply le_plus_l.
  - (* Star *)
    simpl. apply IHre.
Qed.

Lemma pumping_constant_0_false :
  forall T (re : reg_exp T),
    pumping_constant re = 0 -> False.
Proof.
  intros T re H.
  assert (Hp1 : pumping_constant re >= 1).
  { apply pumping_constant_ge_1. }
  rewrite H in Hp1. inversion Hp1.
Qed.

(** 接下来，定义一个把字符串重复（即追加到自身之后）若干次的
    辅助函数会很有用。 *)

Fixpoint napp {T} (n : nat) (l : list T) : list T :=
  match n with
  | 0 => []
  | S n' => l ++ napp n' l
  end.

(** 这个辅助引理在你的抽泵引理证明中也可能有用。 *)

Lemma napp_plus: forall T (n m : nat) (l : list T),
  napp (n + m) l = napp n l ++ napp m l.
Proof.
  intros T n m l.
  induction n as [|n IHn].
  - reflexivity.
  - simpl. rewrite IHn, app_assoc. reflexivity.
Qed.

Lemma napp_star :
  forall T m s1 s2 (re : reg_exp T),
    s1 =~ re -> s2 =~ Star re ->
    napp m s1 ++ s2 =~ Star re.
Proof.
  intros T m s1 s2 re Hs1 Hs2.
  induction m.
  - simpl. apply Hs2.
  - simpl. rewrite <- app_assoc.
    apply MStarApp.
    + apply Hs1.
    + apply IHm.
Qed.

(** （弱）抽泵引理本身是说：若 [s =~ re]，且 [s] 的长度不小于
    [re] 的抽泵常数，则可以把 [s] 拆成三个子串 [s1 ++ s2 ++ s3]，
    使得 [s2] 可以重复任意多次，而重复所得的结果与 [s1]、[s3]
    拼接后仍然匹配 [re]。由于还能保证 [s2] 非空，我们就得到了
    一种（构造性的！）方法，用来生成任意长的、匹配 [re] 的字符串。 *)

(** 这个证明相当长，为了让它更易处理，我们把它拆成了若干个子证明，
    再将它们组装起来证明主引理。

    你的任务是完成这些辅助引理的证明；主引理依赖它们。本章前面
    某个可选练习中关于 [le] 的若干引理在这里可能有用，特别是
    [lt_ge_cases] 和 [plus_le]。 *)

(** **** 练习： 2 stars，标准 (weak_pumping_char) *)
Lemma weak_pumping_char : forall (T : Type) (x : T),
  pumping_constant (Char x) <= length [x] ->
  exists s1 s2 s3 : list T,
    [x] = s1 ++ s2 ++ s3 /\
    s2 <> [ ] /\
    (forall m : nat, s1 ++ napp m s2 ++ s3 =~ Char x).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (weak_pumping_app) *)
Lemma weak_pumping_app : forall (T : Type)
                         (s1 s2 : list T) (re1 re2 : reg_exp T),
  s1 =~ re1 ->
  s2 =~ re2 ->
  (pumping_constant re1 <= length s1 ->
  exists s2 s3 s4 : list T,
    s1 = s2 ++ s3 ++ s4 /\
    s3 <> [ ] /\
    (forall m : nat, s2 ++ napp m s3 ++ s4 =~ re1)) ->
  (pumping_constant re2 <= length s2 ->
    exists s1 s3 s4 : list T,
      s2 = s1 ++ s3 ++ s4 /\
      s3 <> [ ] /\
      (forall m : nat, s1 ++ napp m s3 ++ s4 =~ re2)) ->
  pumping_constant (App re1 re2) <= length (s1 ++ s2) ->
  exists s0 s3 s4 : list T,
    s1 ++ s2 = s0 ++ s3 ++ s4 /\
    s3 <> [ ] /\
    (forall m : nat, s0 ++ napp m s3 ++ s4 =~ App re1 re2).
Proof.
  simpl. intros T s1 s2 re1 re2 Hmatch1 Hmatch2 IH1 IH2 Hlen.
  assert (H : pumping_constant re1 <= length s1 \/
              pumping_constant re2 <= length s2).
  {
    (* 在这里填写 *) admit.
  }
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (weak_pumping_union_l) *)
Lemma weak_pumping_union_l : forall T (s1 : list T) (re1 re2 : reg_exp T),
  s1 =~ re1 ->
  (pumping_constant re1 <= length s1 ->
    exists s2 s3 s4 : list T,
      s1 = s2 ++ s3 ++ s4 /\
      s3 <> [ ] /\
      (forall m : nat, s2 ++ napp m s3 ++ s4 =~ re1)) ->
  pumping_constant (Union re1 re2) <= length s1 ->
  exists s0 s2 s3 : list T,
    s1 = s0 ++ s2 ++ s3 /\
    s2 <> [ ] /\
    (forall m : nat, s0 ++ napp m s2 ++ s3 =~ Union re1 re2).
Proof.
  simpl. intros T s1 re1 re2 Hmatch IH Hlen.
  assert (H : pumping_constant re1 <= length s1).
  {
    (* 在这里填写 *) admit.
  }
  (* 在这里填写 *) Admitted.
(** [] *)

Lemma weak_pumping_union_r : forall T (s2 : list T) (re1 re2 : reg_exp T),
  s2 =~ re2 ->
  (pumping_constant re2 <= length s2 ->
    exists s1 s3 s4 : list T,
      s2 = s1 ++ s3 ++ s4 /\
      s3 <> [ ] /\
      (forall m : nat, s1 ++ napp m s3 ++ s4 =~ re2)) ->
  pumping_constant (Union re1 re2) <= length s2 ->
  exists s1 s0 s3 : list T,
    s2 = s1 ++ s0 ++ s3 /\
    s0 <> [ ] /\
    (forall m : nat, s1 ++ napp m s0 ++ s3 =~ Union re1 re2).
Proof.
  (* 与前一个对称…… *)
  (* 在这里填写 *) Admitted.

(** **** 练习： 2 stars，标准，可选 (weak_pumping_star_zero) *)
Lemma weak_pumping_star_zero : forall T (re : reg_exp T),
  pumping_constant (Star re) <= @length T [] ->
  exists s1 s2 s3 : list T,
    [ ] = s1 ++ s2 ++ s3 /\
    s2 <> [ ] /\
    (forall m : nat, s1 ++ napp m s2 ++ s3 =~ Star re).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准，可选 (weak_pumping_star_app)

    （这里你可能还会用到 [plus_le_cases] 引理。） *)

Lemma weak_pumping_star_app : forall T (s1 s2 : list T) (re : reg_exp T),
  s1 =~ re ->
  s2 =~ Star re ->
  (pumping_constant re <= length s1 ->
    exists s2 s3 s4 : list T,
      s1 = s2 ++ s3 ++ s4
      /\ s3 <> [ ] /\
      (forall m : nat, s2 ++ napp m s3 ++ s4 =~ re)) ->
  (pumping_constant (Star re) <= length s2 ->
    exists s1 s3 s4 : list T,
      s2 = s1 ++ s3 ++ s4 /\
      s3 <> [ ] /\
      (forall m : nat, s1 ++ napp m s3 ++ s4 =~ Star re)) ->
  pumping_constant (Star re) <= length (s1 ++ s2) ->
  exists s0 s3 s4 : list T,
    s1 ++ s2 = s0 ++ s3 ++ s4 /\
    s3 <> [ ] /\
    (forall m : nat, s0 ++ napp m s3 ++ s4 =~ Star re).
Proof.
  simpl. intros T s1 s2 re Hmatch1 Hmatch2 IH1 IH2 Hlen.
  rewrite app_length in *.
  assert (Hs1re1 : length s1 = 0
                \/ (length s1 <> 0 /\ length s1 < pumping_constant re)
                \/ pumping_constant re <= length s1).
  {
    destruct s1 as [| h s1'].
    - (* 在这里填写 *) admit.
    - (* 在这里填写 *) admit.
  }
  (* 在这里填写 *) Admitted.
(** [] *)

Lemma weak_pumping : forall T (re : reg_exp T) s,
  s =~ re ->
  pumping_constant re <= length s ->
  exists s1 s2 s3,
    s = s1 ++ s2 ++ s3 /\
    s2 <> [] /\
    forall m, s1 ++ napp m s2 ++ s3 =~ re.
Proof.
  intros T re s Hmatch.
  induction Hmatch
    as [ | x | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
       | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
       | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2 ].
  - (* MEmpty *)
    simpl. intros contra. inversion contra.
  - apply weak_pumping_char.
  - apply weak_pumping_app; assumption.
  - apply weak_pumping_union_l; assumption.
  - apply weak_pumping_union_r; assumption.
  - apply weak_pumping_star_zero.
  - apply weak_pumping_star_app; assumption.
Qed.

(* ================================================================= *)
(** ** （强）抽泵引理 *)

(** **** 练习： 5 stars，高级，可选 (pumping)

    下面是抽泵引理的常见版本。它除了要求 [s2 <> []] 之外，还把结论
    加强为包含断言 [length s1 + length s2 <= pumping_constant
    re]。 *)

Lemma pumping : forall T (re : reg_exp T) s,
  s =~ re ->
  pumping_constant re <= length s ->
  exists s1 s2 s3,
    s = s1 ++ s2 ++ s3 /\
    s2 <> [] /\
    length s1 + length s2 <= pumping_constant re /\
    forall m, s1 ++ napp m s2 ++ s3 =~ re.

(** 你可能想把下面 weak_pumping 的证明复制过来。 *)
Proof.
  intros T re s Hmatch.
  induction Hmatch
    as [ | x | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
       | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
       | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2 ].
  - (* MEmpty *)
    simpl. intros contra. inversion contra.
  (* 在这里填写 *) Admitted.

End Pumping.
(** [] *)

(* ################################################################# *)
(** * 案例研究：改进反射 *)

(** 我们在 [Logic] 章中已经看到，有时需要把布尔计算与
    [Prop] 中的陈述联系起来。但若像那里那样做这种转换，会让证明脚本
    变得繁琐。请看下面这个定理的证明： *)

Theorem filter_not_empty_In : forall n l,
  filter (fun x => n =? x) l <> [] -> In n l.
Proof.
  intros n l. induction l as [|m l' IHl'].
  - (* l = nil *)
    simpl. intros H. apply H. reflexivity.
  - (* l = m :: l' *)
    simpl. destruct (n =? m) eqn:H.
    + (* n =? m = true *)
      intros _. rewrite eqb_eq in H.
      rewrite H. left. reflexivity.
    + (* n =? m = false *)
      intros H'. right. apply IHl'. apply H'.
Qed.

(** 在 [destruct] 之后的第一个分支中，我们显式地把 [eqb_eq]
    引理应用于对 [n =? m] 做 [destruct] 所生成的等式，从而把假设
    [n =? m = true] 转换为假设 [n = m]；只有借助这一假设 [rewrite]，
    才能完成该情况。 *)

(** 我们可以通过定义一个归纳命题来精简这类推理，该命题为
    [n =? m] 给出更好的【分类讨论原理|Case Analysis Principle】。
    它不会生成假设 [(n =? m) = true]（这种假设通常要先加工一番
    才能使用），而是直接给出我们真正需要的假设：[n = m]。

    沿用 [Logic] 中引入的术语，我们称它为「数上相等的
    反射原理」，并说布尔值 [n =? m] 在命题 [n = m] 中得到
    【反映|Reflect】。 *)

Inductive reflect (P : Prop) : bool -> Prop :=
  | ReflectT (H :   P) : reflect P true
  | ReflectF (H : ~ P) : reflect P false.

(** [reflect] 性质接受两个实参：一个命题 [P] 和一个布尔值
    [b]。它表明性质 [P]【反映】（直观地说，即等价于）布尔值 [b]：
    也就是说，[P] 成立当且仅当 [b = true]。

    为了看清这一点，请注意：按定义，产生 [reflect P true] 证据的
    唯一方式是表明 [P]，然后使用 [ReflectT] 构造子。把这个说法
    反过来看，就意味着我们可以从 [reflect P true] 的证明中提取
    [P] 的证据。

    类似地，表明 [reflect P false] 的唯一方式，是用 [ReflectF]
    构造子给 [~ P] 的证据打上标记。 *)

(** 为了把这些观察派上用场，我们先证明 [P <-> b = true] 与
    [reflect P b] 这两个陈述确实等价。首先是自左向右的蕴含： *)

Theorem iff_reflect : forall P b, (P <-> b = true) -> reflect P b.
Proof.
  (* 已在课上完成 *)
  intros P b H. destruct b eqn:Eb.
  - apply ReflectT. rewrite H. reflexivity.
  - apply ReflectF. rewrite H. intros H'. discriminate.
Qed.

(** 现在由你来证明自右向左的蕴含： *)

(** **** 练习： 2 stars，标准，特别有用 (reflect_iff) *)
Theorem reflect_iff : forall P b, reflect P b -> (P <-> b = true).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 因此，可以把 [reflect] 看作通常的「当且仅当」联结词的一个变体。
    [reflect] 的优点在于：对形如 [reflect P b] 的假设或引理做
    [destruct]，就能对 [b] 分类讨论，【同时】在两个分支中生成
    恰当的假设（第一个子目标中是 [P]，第二个中是 [~ P]）。 *)

(** 下面用 [reflect] 为 [filter_not_empty_In] 给出一个更流畅的证明。

    首先把 [eqb_eq] 引理改写成 [reflect] 的形式： *)

Lemma eqb_spec : forall n m, reflect (n = m) (n =? m).
Proof.
  intros n m. apply iff_reflect. rewrite eqb_eq. reflexivity.
Qed.

(** [filter_not_empty_In] 的证明现在如下。注意，该定理先前的证明中
    对 [destruct] 和 [rewrite] 的调用，在这里合并成了一次对
    [destruct] 的调用。 *)

(** （为了看清这一点，请用 Rocq 分别执行 [filter_not_empty_In]
    的两个证明，观察 [destruct] 第一种情况开始时的证明状态有何
    差异。） *)

Theorem filter_not_empty_In' : forall n l,
  filter (fun x => n =? x) l <> [] ->
  In n l.
Proof.
  intros n l. induction l as [|m l' IHl'].
  - (* l = [] *)
    simpl. intros H. apply H. reflexivity.
  - (* l = m :: l' *)
    simpl. destruct (eqb_spec n m) as [EQnm | NEQnm].
    + (* n = m *)
      intros _. rewrite EQnm. left. reflexivity.
    + (* n <> m *)
      intros H'. right. apply IHl'. apply H'.
Qed.

(** **** 练习： 3 stars，标准，特别有用 (eqb_spec_practice)

    请仿照上面的做法使用 [eqb_spec] 证明以下结论： *)

Fixpoint count n l :=
  match l with
  | [] => 0
  | m :: l' => (if n =? m then 1 else 0) + count n l'
  end.

Theorem eqb_spec_practice : forall n l,
  count n l = 0 -> ~(In n l).
Proof.
  intros n l Hcount. induction l as [| m l' IHl'].
  (* 在这里填写 *) Admitted.
(** [] *)

(** 这个小例子说明，反射能给我们带来一些便利；在规模更大的开发中，
    始终如一地使用 [reflect] 往往能让证明脚本明显更短、更清晰。
    后续各章以及《程序语言基础》中还会出现许多例子。

    这种使用 [reflect] 的做法由【SSReflect】推广开来，它是一个 Rocq
    库，曾被用来形式化数学中的重要结果，包括四色定理和
    Feit-Thompson 定理。SSReflect 这个名字代表
    【小规模反射|Small-Scale Reflection】，即广泛使用反射，把细小的
    证明步骤转化为布尔计算，从而简化它们。 *)

(* ################################################################# *)
(** * 附加练习 *)

(** **** 练习： 3 stars，标准，特别有用 (nostutter_defn)

    为性质构造归纳定义是本课程所需的一项重要技能。试着完全
    独立地解决这个练习。

    我们说一个列表「结巴」，若它连续重复同一元素。（这与「不含
    重复元素」不同：序列 [[1;4;1]] 中元素 [1] 出现了两次，却
    并不结巴。）性质 [nostutter mylist] 意味着 [mylist] 不结巴。
    为 [nostutter] 给出一个归纳定义。 *)

Inductive nostutter {X:Type} : list X -> Prop :=
 (* 在这里填写 *)
.
(** 确保下列每个测试都成功；但若给出的证明对你不适用，可以随意
    修改（注释中的）建议证明。你的定义可能与我们的不同却仍然正确，
    此时示例可能需要不同的证明。（你会注意到，建议证明使用了一些
    我们尚未讨论的策略，以使它们对 [nostutter] 的不同可能定义方式
    更稳健。你大概可以直接取消注释并照原样使用，但也可以用更
    基本的策略证明每个示例。） *)

Example test_nostutter_1: nostutter [3;1;4;1;5;6].
(* 在这里填写 *) Admitted.
(*
  Proof. repeat constructor; apply eqb_neq; auto.
  Qed.
*)

Example test_nostutter_2:  nostutter (@nil nat).
(* 在这里填写 *) Admitted.
(*
  Proof. repeat constructor; apply eqb_neq; auto.
  Qed.
*)

Example test_nostutter_3:  nostutter [5].
(* 在这里填写 *) Admitted.
(*
  Proof. repeat constructor; auto. Qed.
*)

Example test_nostutter_4:      not (nostutter [3;1;1;4]).
(* 在这里填写 *) Admitted.
(*
  Proof. intro.
  repeat match goal with
    h: nostutter _ |- _ => inversion h; clear h; subst
  end.
  contradiction; auto. Qed.
*)

(* 不要修改下面这行： *)
Definition manual_grade_for_nostutter : option (nat*string) := None.
(** [] *)

(** **** 练习： 4 stars，高级 (filter_challenge)

    让我们证明在 [Poly] 章中我们对 [filter] 的定义符合一个
    抽象规约。下面用英文非形式化地写出这一规约：

    若列表 [l] 包含与 [l1] 和 [l2] 完全相同的元素，顺序也与
    [l1] 和 [l2] 相同（但可能交错），则称 [l] 是 [l1] 与 [l2]
    的【有序归并|In-order Merge】。例如，

    [1;4;6;2;3]

    是

    [1;6;2]

    与

    [4;3].

    的有序归并。现在设有集合 [X]、函数 [test: X->bool]
    和类型为 [list X] 的列表 [l]。进一步假设 [l] 是两个列表
    [l1] 与 [l2] 的有序归并，使得 [l1] 中每一项都满足 [test]，
    而 [l2] 中没有一项满足 [test]。则 [filter test l = l1]。

    首先定义一个列表是另两个列表的归并意味着什么。请用归纳关系
    而非 [Fixpoint] 来定义。 *)

Inductive merge {X:Type} : list X -> list X -> list X -> Prop :=
(* 在这里填写 *)
.

Theorem merge_filter : forall (X : Set) (test: X->bool) (l l1 l2 : list X),
  merge l1 l2 l ->
  All (fun n => test n = true) l1 ->
  All (fun n => test n = false) l2 ->
  filter test l = l1.
Proof.
  (* 在这里填写 *) Admitted.

(* 在这里填写 *)

(** [] *)

(** **** 练习： 5 stars，高级，可选 (filter_challenge_2)

    刻画 [filter] 行为的另一种方式是这样的：在 [l] 的所有
    满足「[test] 对其每个成员都求值为 [true]」这一性质的子序列
    中，[filter test l] 是最长的。形式化这一断言并证明它。 *)

(* 在这里填写

    [] *)

(** **** 练习： 4 stars，标准，可选 (palindromes)

    【回文|Palindrome】是正读反读都相同的序列。

    - 在 [list X] 上定义一个归纳命题 [pal]，刻画何为回文。
      （提示：你需要三种情况。）

    - 证明 ([pal_app_rev])：

       forall l, pal (l ++ rev l).

    - 证明 ([pal_rev])：

       forall l, pal l -> l = rev l.

    作为额外加分，试着用该类型只有【单个】构造子的
    替代定义来证明相同的定理：

        forall l, l = rev l -> pal l
*)

Inductive pal {X:Type} : list X -> Prop :=
(* 在这里填写 *)
.

Theorem pal_app_rev : forall (X:Type) (l : list X),
  pal (l ++ (rev l)).
Proof.
  (* 在这里填写 *) Admitted.

Theorem pal_rev : forall (X:Type) (l: list X) , pal l -> l = rev l.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 5 stars，标准，可选 (palindrome_converse)

    同样地，逆方向由于缺少证据而明显更难。用你在上一练习中对
    [pal] 的定义，证明

     forall l, l = rev l -> pal l.
*)

Theorem palindrome_converse: forall {X: Type} (l: list X),
    l = rev l -> pal l.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，高级，可选 (NoDup)

    回顾 [Logic] 章中 [In] 性质的定义，它断言值 [x] 在列表
    [l] 中至少出现一次： *)

Module RecallIn.
   Fixpoint In (A : Type) (x : A) (l : list A) : Prop :=
     match l with
     | [] => False
     | x' :: l' => x' = x \/ In A x l'
     end.
End RecallIn.

(** 你的第一个任务是用 [In] 定义命题 [disjoint X l1 l2]：当 [l1] 与
    [l2] 是没有公共元素的列表（元素类型为 [X]）时，它恰好可证。 *)

(* 在这里填写 *)

(** 接着用 [In] 定义归纳命题 [NoDup X l]：当 [l] 是一个成员两两
    不同的列表（元素类型为 [X]）时，它恰好可证。例如，
    [NoDup nat [1;2;3;4]] 和 [NoDup bool []] 应可证，而
    [NoDup nat [1;2;1]] 和 [NoDup bool [true;true]] 则不应可证。 *)

(* 在这里填写 *)

(** 最后，陈述并证明一个或多个联系 [disjoint]、[NoDup] 和
    [++]（列表追加）的有趣定理。 *)

(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_NoDup_disjoint_etc : option (nat*string) := None.
(** [] *)

(** **** 练习： 5 stars，高级，可选 (pigeonhole_principle)

    【鸽巢原理|Pigeonhole Principle】陈述了关于计数的一个基本事实：
    若把超过 [n] 个物品分配进 [n] 个鸽巢，则某个鸽巢必定至少含有
    两个物品。
    常常会出现这样的情况：这个关于数的看似平凡的事实，
    却需要不简单的工具才能证明。而我们现在已经具备足够的工具了…… *)

(** 先证明一个简单而有用的引理。 *)

Lemma in_split : forall (X:Type) (x:X) (l:list X),
  In x l ->
  exists l1 l2, l = l1 ++ x :: l2.
Proof.
  (* 在这里填写 *) Admitted.

(** 现在定义性质 [repeats]，使得 [repeats X l] 断言 [l] 至少
    包含一个重复元素（类型为 [X]）。 *)

Inductive repeats {X:Type} : list X -> Prop :=
  (* 在这里填写 *)
.

(* 不要修改下面这行： *)
Definition manual_grade_for_check_repeats : option (nat*string) := None.

(** 现在，下面是形式化鸽巢原理的一种方式。假设列表 [l2] 表示
    鸽巢标签的列表，列表 [l1] 表示分配给一组物品的标签。若物品
    数量多于标签数量，则至少有两个物品必须具有相同的标签，即
    列表 [l1] 必须包含重复。

    若用 [excluded_middle] 假设证明 [In] 是可判定的，即
    [forall x l, (In x l) \/ ~ (In x l)]，这个证明会容易得多。
    然而，也可以在【不】假设 [In] 可判定的情况下让证明通过；
    若你设法做到这一点，就不需要 [excluded_middle] 假设。 *)
Theorem pigeonhole_principle: excluded_middle ->
  forall (X:Type) (l1  l2:list X),
  (forall x, In x l1 -> In x l2) ->
  length l2 < length l1 ->
  repeats l1.
Proof.
  intros EM X l1. induction l1 as [|x l1' IHl1'].
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 扩展练习：经验证的正则表达式匹配器 *)

(** 我们现已在正则表达式和多态列表上定义了匹配关系。我们可以用
    这样的定义来手工证明给定正则表达式匹配给定字符串，
    但它没有给出可运行的程序来自动判定匹配。

    我们自然希望：能把构造匹配关系证据的归纳规则转写成某个
    递归函数的各个分支，该函数通过对给定正则表达式递归来反映
    这一关系。然而，要定义这样一个函数，使给定的正则表达式成为
    Rocq 所能识别的递归变量，似乎并不容易。因此，Rocq 不会接受
    该函数总是终止。

    经过高度优化的正则匹配器通过把给定正则表达式翻译成状态机，
    再判定状态机是否接受给定字符串来完成匹配。不过，正则匹配也
    可以用一种纯粹在字符串和正则表达式上操作的算法来实现，无需
    定义和维护状态机之类的额外数据类型。我们将实现这样一个算法，
    并验证其值反映匹配关系。 *)

(** 我们将实现一个正则表达式匹配器，匹配表示为 ASCII 字符列表
    的字符串： *)
From Stdlib Require Import Strings.Ascii.

Definition string := list ascii.

(** Rocq 标准库对 ASCII 字符串另有一个不同的归纳定义。然而，为了
    应用已有的匹配关系定义，我们将采用上面把字符串定义为 ASCII
    字符列表的做法。

    我们也可以在多态列表而非专门在 ASCII 字符列表上定义正则匹配器。
    我们将实现的匹配算法需要能够测试给定列表中元素的相等性，因此
    需要给定一个相等性测试函数。把针对这种设定给出的定义、定理和证明
    加以泛化会有点繁琐，但可行。 *)

(** 正则匹配器的正确性证明将结合两类性质：正则匹配函数的性质，
    以及 [match] 关系中不依赖于匹配函数的性质。我们现在先证明
    后一类性质。其中大多数性质的证明很直接，已提供给你；不过仍有
    少数关键引理留给你证明。 *)

(** 每个可证的 [Prop] 都等价于 [True]。 *)
Lemma provable_equiv_true : forall (P : Prop), P -> (P <-> True).
Proof.
  intros.
  split.
  - intros. constructor.
  - intros _. apply H.
Qed.

(** 若一个 [Prop] 的否定可证，则它等价于 [False]。 *)
Lemma not_equiv_false : forall (P : Prop), ~P -> (P <-> False).
Proof.
  intros.
  split.
  - apply H.
  - intros. destruct H0.
Qed.

(** [EmptySet] 不匹配任何字符串。 *)
Lemma null_matches_none : forall (s : string), (s =~ EmptySet) <-> False.
Proof.
  intros.
  apply not_equiv_false.
  unfold not. intros. inversion H.
Qed.

(** [EmptyStr] 只匹配空字符串。 *)
Lemma empty_matches_eps : forall (s : string), s =~ EmptyStr <-> s = [ ].
Proof.
  split.
  - intros. inversion H. reflexivity.
  - intros. rewrite H. apply MEmpty.
Qed.

(** [EmptyStr] 不匹配任何非空字符串。 *)
Lemma empty_nomatch_ne : forall (a : ascii) s, (a :: s =~ EmptyStr) <-> False.
Proof.
  intros.
  apply not_equiv_false.
  unfold not. intros. inversion H.
Qed.

(** [Char a] 不匹配以非 [a] 字符开头的任何字符串。 *)
Lemma char_nomatch_char :
  forall (a b : ascii) s, b <> a -> (b :: s =~ Char a <-> False).
Proof.
  intros.
  apply not_equiv_false.
  unfold not.
  intros.
  apply H.
  inversion H0.
  reflexivity.
Qed.

(** 若 [Char a] 匹配非空字符串，则该字符串的尾部为空。 *)
Lemma char_eps_suffix : forall (a : ascii) s, a :: s =~ Char a <-> s = [ ].
Proof.
  split.
  - intros. inversion H. reflexivity.
  - intros. rewrite H. apply MChar.
Qed.

(** [App re0 re1] 匹配字符串 [s] 当且仅当 [s = s0 ++ s1]，其中
    [s0] 匹配 [re0] 且 [s1] 匹配 [re1]。 *)
Lemma app_exists : forall (s : string) re0 re1,
  s =~ App re0 re1 <->
  exists s0 s1, s = s0 ++ s1 /\ s0 =~ re0 /\ s1 =~ re1.
Proof.
  intros.
  split.
  - intros. inversion H. exists s1, s2. split.
    * reflexivity.
    * split. apply H3. apply H4.
  - intros [ s0 [ s1 [ Happ [ Hmat0 Hmat1 ] ] ] ].
    rewrite Happ. apply (MApp s0 _ s1 _ Hmat0 Hmat1).
Qed.

(** **** 练习： 3 stars，标准，可选 (app_ne)

    [App re0 re1] 匹配 [a::s]，当且仅当下列两种情况之一成立：
    [re0] 匹配空字符串且 [a::s] 匹配 [re1]；或者 [s = s0 ++ s1]，
    其中 [a::s0] 匹配 [re0] 且 [s1] 匹配 [re1]。

    尽管这是纯粹关于匹配关系的性质，它却是我们正则匹配器设计背后
    的关键观察。所以 (1) 花时间理解它，(2) 证明它，(3) 留意你稍后
    将如何使用它。 *)
Lemma app_ne : forall (a : ascii) s re0 re1,
  a :: s =~ (App re0 re1) <->
  ([ ] =~ re0 /\ a :: s =~ re1) \/
  exists s0 s1, s = s0 ++ s1 /\ a :: s0 =~ re0 /\ s1 =~ re1.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** [s] 被 [Union re0 re1] 匹配当且仅当 [s] 被 [re0] 匹配或
    [s] 被 [re1] 匹配。 *)
Lemma union_disj : forall (s : string) re0 re1,
  s =~ Union re0 re1 <-> s =~ re0 \/ s =~ re1.
Proof.
  intros. split.
  - intros. inversion H.
    + left. apply H2.
    + right. apply H1.
  - intros [ H | H ].
    + apply MUnionL. apply H.
    + apply MUnionR. apply H.
Qed.

(** **** 练习： 3 stars，标准，可选 (star_ne)

    [a::s] 被 [Star re] 匹配，当且仅当 [s = s0 ++ s1]，其中
    [a::s0] 被 [re] 匹配且 [s1] 被 [Star re] 匹配。与 [app_ne]
    一样，这一观察很关键，所以要理解它、证明它并记住它。

    提示：你需要做归纳。可以作为归纳证明对象的 [Prop] 有不少
    合理的候选。唯一可行的是把 [iff] 拆成两个蕴含，并对
    [a :: s =~ Star re] 的证据做归纳来证明其中一个；另一个蕴含
    无需归纳即可证明。

    为了对正确的性质做归纳，你需要用 [remember] 策略把
    [a :: s =~ Star re] 改写成关于一般变量的 [Prop]。 *)

Lemma star_ne : forall (a : ascii) s re,
  a :: s =~ Star re <->
  exists s0 s1, s = s0 ++ s1 /\ a :: s0 =~ re /\ s1 =~ Star re.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们的正则匹配器定义将包含两个 [Fixpoint] 函数。第一个函数，
    给定正则表达式 [re]，将求值为一个反映 [re] 是否匹配空字符串
    的值。该函数将满足如下性质： *)
Definition refl_matches_eps m :=
  forall re : reg_exp ascii, reflect ([ ] =~ re) (m re).

(** **** 练习： 2 stars，标准，可选 (match_eps)

    补全 [match_eps] 的定义，使其测试给定正则表达式是否匹配
    空字符串： *)
Fixpoint match_eps (re: reg_exp ascii) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (match_eps_refl)

    现在，证明 [match_eps] 确实测试给定正则表达式是否匹配空
    字符串。（提示：你会想用反射引理 [ReflectT] 和 [ReflectF]。） *)
Lemma match_eps_refl : refl_matches_eps match_eps.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们将定义其他使用 [match_eps] 的函数。然而，在关于这些函数的
    所有证明中，你需要用到的 [match_eps] 的唯一性质是
    [match_eps_refl]。 *)

(** 我们的正则匹配器要执行的关键操作，是迭代地构造一串
    正则表达式的【导数|Derivative】。对每个字符 [a] 和正则表达式 [re]，
    [re] 在 [a] 上的导数是一个正则表达式，它匹配被 [re] 匹配且
    以 [a] 开头的所有字符串后缀。也就是说，若 [re'] 与 [re] 满足如下
    关系，则 [re'] 是 [re] 在 [a] 上的导数： *)

Definition is_der re (a : ascii) re' :=
  forall s, a :: s =~ re <-> s =~ re'.

(** 若函数 [d] 在给定字符 [a] 和正则表达式 [re] 时求值为 [re]
    在 [a] 上的导数，则称 [d] 导出字符串。也就是说，[d] 满足
    如下性质： *)
Definition derives d := forall a re, is_der re a (d a re).

(** **** 练习： 3 stars，标准，可选 (derive)

    定义 [derive] 使其导出字符串。一种自然的实现在某些情况下
    使用 [match_eps] 来判定关键正则表达式是否匹配空字符串。 *)
Fixpoint derive (a : ascii) (re : reg_exp ascii) : reg_exp ascii
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** [derive] 函数应通过下列测试。每个测试都在某个将由我们的
    正则匹配器求值的表达式与匹配器必须返回的最终值之间建立等式。
    每个测试都标注了它所反映的匹配事实。 *)
Example c := ascii_of_nat 99.
Example d := ascii_of_nat 100.

(** "c" =~ EmptySet: *)
Example test_der0 : match_eps (derive c (EmptySet)) = false.
Proof.
  (* 在这里填写 *) Admitted.

(** "c" =~ Char c: *)
Example test_der1 : match_eps (derive c (Char c)) = true.
Proof.
  (* 在这里填写 *) Admitted.

(** "c" =~ Char d: *)
Example test_der2 : match_eps (derive c (Char d)) = false.
Proof.
  (* 在这里填写 *) Admitted.

(** "c" =~ App (Char c) EmptyStr: *)
Example test_der3 : match_eps (derive c (App (Char c) EmptyStr)) = true.
Proof.
  (* 在这里填写 *) Admitted.

(** "c" =~ App EmptyStr (Char c): *)
Example test_der4 : match_eps (derive c (App EmptyStr (Char c))) = true.
Proof.
  (* 在这里填写 *) Admitted.

(** "c" =~ Star c: *)
Example test_der5 : match_eps (derive c (Star (Char c))) = true.
Proof.
  (* 在这里填写 *) Admitted.

(** "cd" =~ App (Char c) (Char d): *)
Example test_der6 :
  match_eps (derive d (derive c (App (Char c) (Char d)))) = true.
Proof.
  (* 在这里填写 *) Admitted.

(** "cd" =~ App (Char d) (Char c): *)
Example test_der7 :
  match_eps (derive d (derive c (App (Char d) (Char c)))) = false.
Proof.
  (* 在这里填写 *) Admitted.

(** **** 练习： 4 stars，标准，可选 (derive_corr)

    证明 [derive] 事实上总是导出字符串。

    提示：有一种证明对 [re] 做归纳，不过你需要通过泛化适当的项，
    仔细选择要归纳证明的性质。

    提示：若你的 [derive] 定义对某个特定正则表达式 [re] 应用了
    [match_eps]，自然的证明会对 [re] 应用 [match_eps_refl] 并
    [destruct] 其结果，生成带有「[re] 匹配或不匹配空字符串」
    这一假设的分支。

    提示：用上面已证的引理可省下相当多工作。特别是，为证明归纳
    中的许多情形，可用上面的逻辑等价引理，把关于复杂正则表达式的
    [Prop]（如 [s =~ Union re0 re1]）重写为关于简单正则表达式的
    [Prop] 的布尔组合（如 [s =~ re0 \/ s =~ re1]）。
    然后可用 [intro] 和 [destruct] 自然地论证这些 [Prop]。 *)
Lemma derive_corr : derives derive.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们将用 [derive] 定义正则匹配器。然而，在关于匹配器性质的
    所有证明中，你需要用到的 [derive] 的唯一性质是
    [derive_corr]。 *)

(** 若函数 [m] 在给定字符串 [s] 和正则表达式 [re] 时，求值为一个
    反映 [re] 是否匹配 [s] 的值，则称 [m]【匹配正则表达式|Matches Regexes】。
    也就是说，[m] 满足如下性质： *)
Definition matches_regex m : Prop :=
  forall (s : string) re, reflect (s =~ re) (m s re).

(** **** 练习： 2 stars，标准，可选 (regex_match)

    补全 [regex_match] 的定义，使其匹配正则表达式。 *)
Fixpoint regex_match (s : string) (re : reg_exp ascii) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (regex_match_correct)

    最后，证明 [regex_match] 事实上匹配正则表达式。

    提示：若你的 [regex_match] 定义对正则表达式 [re] 应用了
    [match_eps]，自然的证明会对 [re] 应用 [match_eps_refl] 并
    [destruct] 其结果，从而分两种情况：假设 [re] 匹配空字符串，
    或假设它不匹配空字符串。

    提示：若对 [regex_match] 的定义在字符 [x] 和正则表达式
    [re] 上应用 [derive]，自然的证明会对 [x] 和 [re] 应用
    [derive_corr]，从而在给定 [s =~ derive x re] 时证明
    [x :: s =~ re]，反之亦然。 *)
Theorem regex_match_correct : matches_regex regex_match.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* 2026-12-03 20:26 *)
