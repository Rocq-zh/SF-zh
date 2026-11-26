(** * IndProp: 归纳定义的命题 *)

Set Warnings "-notation-overridden".
From LF Require Export Logic.

(* ################################################################# *)
(** * 归纳定义的命题 *)

(** 在 [Logic] 一章中，我们学过多种写命题的方式：合取、
    析取、存在量词，等等。

    本章再引入一种新工具：
    【归纳定义的命题|Inductively Defined Propositions】。

    先看几个例子... *)

(* ================================================================= *)
(** ** 示例：考拉兹猜想 *)

(** 【考拉兹猜想|Collatz Conjecture】是数论中一个著名的开放问题。

    陈述很简单。先在自然数上定义函数 [csf]
    （[csf] 即「【考拉兹步骤函数|Collatz Step Function」）： *)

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

  同样地，如果从 [19] 开始，我们会得到更长的序列 [19, 58, 29, 88,
  44, 22, 11, 34, 17, 52, 26, 13, 40, 20, 10, 5, 16, 8, 4, 2, 1]。

  两列最终都会到 [1]。考拉兹的问题是：从任意正自然数开始的序列，
  是否都保证最终到达 [1]？ *)

(** 要在 Rocq 中形式化这个问题，可以先试定义一个【递归函数|Recursive Function】，
计算这样的序列到达 [1] 所需的总步数。 *)

Fail Fixpoint reaches1_in (n : nat) : nat :=
  if n =? 1 then 0
  else 1 + reaches1_in (csf n).

(** 这个定义在标准编程语言里能写。但 Rocq 的【终止检查器|Termination
  Checker】会拒绝它：递归调用的实参 [csf n] 并不比 [n]「显然更小」。

  这限制并非毫无意义：Rocq 中的函数必须是【全函数|Total Function】，
  才能保证【逻辑一致性|Logical Consistency】。

  再聪明的终止检查器也解决不了：判定这个函数是否为全函数，
  就等价于解决考拉兹猜想！ *)

(** 另一个想法：把「在考拉兹序列中最终到达 [1]」表示成关于数字的
  【递归定义的性质|Recursively Defined Property】[Collatz_holds_for : nat -> Prop]。 *)

Fail Fixpoint Collatz_holds_for (n : nat) : Prop :=
  match n with
  | 0 => False
  | 1 => True
  | _ => if even n then Collatz_holds_for (div2 n)
                   else Collatz_holds_for ((3 * n) + 1)
  end.

(** 这个递归函数同样会被拒绝：原则上能说服 Rocq
  认定 [div2 n] 比 [n] 小，却无法说服它认定 [(3 * n) + 1]
  比 [n] 小！ *)

(** 还有另一种做法：把「在考拉兹序列中最终到达 [1]」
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

(** 用 Rocq 形式化来说，[Collatz_holds_for]
  的性质是【归纳定义的|Inductively Defined】：*)

Inductive Collatz_holds_for : nat -> Prop :=
  | Chf_one : Collatz_holds_for 1
  | Chf_even (n : nat) : even n = true ->
                         Collatz_holds_for (div2 n) ->
                         Collatz_holds_for n
  | Chf_odd (n : nat) :  even n = false ->
                         Collatz_holds_for ((3 * n) + 1) ->
                         Collatz_holds_for n.

(** 这里用 Rocq 的【归纳|Inductive】定义机制刻画该性质：
  陈述「考拉兹猜想对……成立」成立的三种方式：(1) 对 [1] 成立；
  (2) 若对 [div2 n] 成立且 [n] 为偶数，则对 [n] 成立；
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

(** 考拉兹猜想说的是：从任意正自然数出发的序列，最终都会到达 [1]： *)

Conjecture collatz : forall n, n <> 0 -> Collatz_holds_for n.

(** 若你能证明这个猜想，前途光明，会成为优秀的数论学者！
    但也别在它上面花太久：它自 1937 年起就一直悬而未决。 *)

(* ================================================================= *)
(** ** 示例：用于比较数字的二元关系 *)

(** 在集合 [X] 上的一个二元【关系|Relation】的 Rocq 类型为 [X -> X -> Prop]。
    这是一族用两个元素参数化的命题，也就是关于一对元素的命题。 *)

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
    是包含 [R] 且满足传递性的最小关系。它可以由下面三条规则来定义：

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

(** 例如，假设我们在一群人上定义一个【父母关系|Parent Of Relation】
    （即「某人是某人的父母」）…… *)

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
    是包含 [R]、且自反传递的最小关系。它可以由下面三条规则来定义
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

(** 把考拉兹步骤关系与自反传递闭包结合，可定义
    【考拉兹多步|Collatz Multi-Step】关系（[cms]）：
    数字 [n] 经零步或多步考拉兹步骤到达另一数字 [m]： *)

Definition cms n m := clos_refl_trans cs n m.
Conjecture collatz' : forall n, n <> 0 -> cms n 1.

(** 用 [clos_refl_trans] 定义的 [cms] 关系，
    比直接定义的 [Collatz_holds_for] 允许更有趣的推导，
    不只是线性的推导：

csf 16 = 8         csf 8 = 4         csf 4 = 2         csf 2 = 1
--------(rt_step)  -------(rt_step)  -------(rt_step)  -------(rt_step)
cms 16 8           cms 8 4           cms 4 2           cms 2 1
-------------------------(rt_trans)  ------------------------(rt_trans)
        cms 16 4                              cms 4 1
        ---------------------------------------------(rt_trans)
                           cms 16 1
*)

(** **** Exercise: 1 star, standard, optional (clos_refl_trans_sym)

    你会如何修改上面的 [clos_refl_trans] 定义，
    以便定义自反、对称与传递闭包？ *)

(* FILL IN HERE

    [] *)

(* ================================================================= *)
(** ** 示例：排列 *)

(** 熟悉的数学概念【排列|Permutation】也有优雅表述：
    把它表示成归纳关系。为简单起见，只关注恰好含三个
    元素的列表的排列。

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
      - 如果 [l2] 可以通过交换第一个元素和第二个元素从 [l1] 得到，
        那么 [l2] 就是 [l1] 的一个排列。
      - 如果 [l2] 可以通过交换第二个元素和第三个元素从 [l1] 得到，
        那么 [l2] 就是 [l1] 的一个排列。
      - 如果 [l2] 是 [l1] 的一个排列，且 [l3] 是 [l2] 的一个排列，
        那么 [l3] 就是 [l1] 的一个排列。 *)

(** 在 Rocq 中，[Perm3] 由如下归纳定义给出： *)

Inductive Perm3 {X : Type} : list X -> list X -> Prop :=
  | perm3_swap12 (a b c : X) :
      Perm3 [a;b;c] [b;a;c]
  | perm3_swap23 (a b c : X) :
      Perm3 [a;b;c] [a;c;b]
  | perm3_trans (l1 l2 l3 : list X) :
      Perm3 l1 l2 -> Perm3 l2 l3 -> Perm3 l1 l3.

(** **** Exercise: 1 star, standard, optional (perm)

    根据这个定义，[[1;2;3]] 是它自身的一个排列吗？ *)

(* FILL IN HERE

    [] *)

(* ================================================================= *)
(** ** 示例：偶数性（重温） *)

(** 在前面的章节中，我们已经见过两种表述 [n] 为偶数的方式了：

      (1) [even n = true] (使用递归布尔函数 [even]），或者

      (2) [exists k, n = double k] （使用存在量词）。 *)

(** 后面章节会一直用第三种方式：若能由下面两条规则
    【建立|Establish】一个数字的偶数性，该数字就是偶数：

                          ---- (ev_0)
                          ev 0

                          ev n
                      ------------ (ev_SS)
                      ev (S (S n))
*)

(** 直观地说，这些规则是说：
       - 数字 [0] 是偶数。
       - 如果 [n] 是偶数，那么 [S (S n)] 也是偶数。 *)

(**（这样定义偶数性也许有点令人困惑：
    我们已经见过两种不错的定义。之所以用它作贯穿始终的例子，
    是因为它既简单又紧凑。不过很快就会回到上面那些更有说服力的例子。） *)

(** 为展示这个新的偶数性定义如何工作，考虑如何证明 [4] 是偶数。

                           ---- (ev_0)
                           ev 0
                       ------------ (ev_SS)
                       ev (S (S 0))
                   -------------------- (ev_SS)
                   ev (S (S (S (S 0))))
*)

(** 用文字说：要证 [4] 是偶数，按 [ev_SS]，
    只需证 [2] 是偶数。而 [2] 又由 [ev_SS] 保证，
    只要能证 [0] 是偶数。最后这条直接由 [ev_0] 推出。 *)

(** 可以把上面关于偶数性的非形式定义，译成正式的
    [Inductive] 声明：每一种「数字为偶数的方式」都对应
    一个单独的【构造子|Constructor】： *)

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
    强迫 [nil] 和 [cons] 的结果为同一个类型（[list X]）。
    如果在定义 [ev] 时将 [nat] 置于冒号左侧，就会得到如下错误： *)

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

(** 这些证据构造子可看作「偶数性的原始证据」，日后可像已证定理一样使用。
    具体说，可把 Rocq 的 [apply] 与构造子名称配合，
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

(** **** Exercise: 1 star, standard (ev_double) *)
Theorem ev_double : forall n,
  ev (double n).
Proof.
  (* FILL IN HERE *) Admitted.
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
    （注意，当自然数和列表从语境中可以明确推断时，Rocq 的类型
    检查器不仅能推断类型，还能推断出它们。） *)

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

(** **** Exercise: 1 star, standard (Perm3) *)
Lemma Perm3_ex1 : Perm3 [1;2;3] [2;3;1].
Proof.
  (* FILL IN HERE *) Admitted.

Lemma Perm3_refl : forall (X : Type) (a b c : X),
  Perm3 [a;b;c] [a;b;c].
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 在证明中使用证据 *)

(** 除了【构造|Constructing】表示某个数是偶数的证据外，我们也可以
    【解构|Destruct】这样的证据，论证它可能是如何构造出来的。

    用 [Inductive] 定义 [ev]，既告诉 Rocq 构造子 [ev_0]
    与 [ev_SS] 是构造某数为 [ev] 证据的有效方式，
    也告诉它这两个是【唯一|Only】方式。 *)

(** 换句话说，若有人给我们命题 [ev n] 的证据 [E]，则 [E]
    必是以下两种之一：

      - [E = ev_0] 且 [n = O]，或
      - [E = ev_SS n' E'] 且 [n = S (S n')]，其中 [E'] 是
        [ev n'] 的证据。 *)

(** 这暗示着，分析形如 [ev n] 的假设应当是可行的，正如我们
    分析归纳定义的数据结构那样；特别地，应当可以对这类证据进行
    【分类讨论|Case Analysis】或【归纳|Induction】。让我们看几个
    示例，看看实践中这意味着什么。 *)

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

(** **** Exercise: 1 star, standard (le_inversion)

    让我们为 [le] 证明一个类似的反演引理。 *)
Lemma le_inversion : forall (n m : nat),
  le n m ->
  (n = m) \/ (exists m', m = S m' /\ le n m').
Proof.
  (* FILL IN HERE *) Admitted.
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
    类似的 [as] 注解，可自己命名，而非让 Rocq 选名。 *)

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

(** **** Exercise: 1 star, standard (inversion_practice)

    用 [inversion] 证明以下结果。（作为额外练习，你也可以用反演
    引理来证明它。） *)

Theorem SSSSev__even : forall n,
  ev (S (S (S (S n)))) -> ev n.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (ev5_nonsense)

    用 [inversion] 证明以下结果。 *)

Theorem ev5_nonsense :
  ev 5 -> 2 + 2 = 9.
Proof.
  (* FILL IN HERE *) Admitted.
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

(** 上面的 [ev_double] 练习让我们容易表明：新的偶性
    概念蕴含先前的两个概念（由 [Logic] 的
    [even_bool_prop]，已知那两个彼此等价）。要表明三者一致，
    只需下面的引理。 *)

Lemma ev_Even_firsttry : forall n,
  ev n -> Even n.
Proof.
  (* WORKED IN CLASS *) unfold Even. intros n E.

(** We start by instantiating the existential with [div2 n]: *)

  exists (div2 n).
(** 我们接下来证明 [n = double (div2 n)]，已知 [E : ev n]。
    我们可以尝试对 [n] 做分类讨论或归纳。但由于 [ev] 出现在 [E] 中，
    这一策略似乎不太有希望，因为（如我们之前指出的）归纳假设会谈及
    [n-1]（它并非偶数！）。因此，似乎最好先对证据 [E] 进行
    [inversion]。事实上，第一种情况可以平凡地解决。 *)

  inversion E as [EQ' | n' E' EQ'].
  - (* E = ev_0 *) reflexivity.

  - (* E = ev_SS n' E' *)
    simpl. f_equal. f_equal.
(** 不幸的是，第二种情况更难。我们需要证明 [n' = double (div2 n')]，
    但这是我们之前尝试证明的关于 [double] and [div2] 的事实的另一个实例，
    只不过用 [n'] 替代了 [n]。

    我们确实有证据 [E' : ev n']，但我们缺少对应该证据的归纳假设。
    所以我们卡住了！ *)
Abort.

(* ================================================================= *)
(** ** 对证据进行归纳 *)

(** 若这段故事听起来熟悉，并非巧合：在 [Induction] 中，
    我们试图用分类讨论去证其实需要归纳的结果时，曾遇到过
    类似问题。这一次，答案又是……归纳！ *)

(** 对证据用 [induction]，与对数据用它时相同。Rocq 为每个
    可能用于构造该证据的构造子各生成一个子目标，同时为所讨论性质的
    每个递归出现提供一个归纳假设。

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

(** **** Exercise: 2 stars, standard (ev_sum) *)
Theorem ev_sum : forall n m, ev n -> ev m -> ev (n + m).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced, especially useful (ev_ev__ev) *)
Theorem ev_ev__ev : forall n m,
  ev (n+m) -> ev n -> ev m.
  (* 提示：这里你可以尝试对两份证据之一进行归纳。
      若其中一个不行，就试另一个。 *)
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (ev_plus_plus)

    本练习无需归纳或分类讨论即可完成。
    不过，你需要一个巧妙的断言和一些繁琐的重写。
    提示：[(n+m) + (n+p)] 是偶数吗？ *)

Theorem ev_plus_plus : forall n m p,
  ev (n+m) -> ev (n+p) -> ev (m+p).
Proof.
  (* FILL IN HERE *) Admitted.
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

(** 我们说类型 [X] 上的关系是【对角的|Diagonal】的，若它细化了
    恒等关系，也就是说，若 [R x y] 蕴含 [x = y]。 *)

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

(** **** Exercise: 4 stars, advanced, optional (ev'_ev)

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
 (* FILL IN HERE *) Admitted.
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

(** **** Exercise: 2 stars, standard (Perm3_In) *)
Lemma Perm3_In : forall (X : Type) (x : X) (l1 l2 : list X),
    Perm3 l1 l2 -> In x l1 -> In x l2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (Perm3_NotIn) *)
Lemma Perm3_NotIn : forall (X : Type) (x : X) (l1 l2 : list X),
    Perm3 l1 l2 -> ~In x l1 -> ~In x l2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (NotPerm3)

    要证明某物并非排列是相当棘手的。上面的一些引理，如
    [Perm3_In]，对此可能有用。 *)
Example Perm3_example2 : ~ Perm3 [1;2;3] [1;2;4].
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 用归纳关系练习 *)

(** 以数为参数的命题（如 [ev]）可以看作一种【性质|Property】，
    也就是说，它定义了 [nat] 的一个子集，即那些使命题可证的数。
    同样地，双参数命题可以看作一种【关系|Relation】，也就是说，
    它定义了一组使命题可证的数对。 *)

Module Playground.

(** 与性质一样，关系也可以归纳地定义。一个有用的示例是数上的
    「小于等于」关系，我们上面已简要见过。 *)

Inductive le : nat -> nat -> Prop :=
  | le_n (n : nat)                : le n n
  | le_S (n m : nat) (H : le n m) : le n (S m).

Notation "n <= m" := (le n m).

(** （这次我们把定义写得略有不同：给构造子的实参加了显式
    名字，并把它们移到冒号的左边。） *)

(** 使用构造子 [le_n] 和 [le_S] 对 [<=] 相关事实的证明，遵循
    与上面 [ev] 等性质证明相同的模式。我们可以 [apply] 构造子来证明
    [<=] 目标（例如表明 [3<=3] 或 [3<=6]），也可以使用 [inversion]
    等策略从语境中的 [<=] 假设提取信息（例如证明 [(2 <= 1) ->
    2+2=5]。） *)

(** 下面是对该定义的一些健全性检查。（注意：它们虽与前几讲
    测函数用的简单「单元测试」同类，却必须显式构造证明。
    [simpl] 和 [reflexivity] 并不管用，因为证明不只是简化计算。） *)

Theorem test_le1 :
  3 <= 3.
Proof.
  (* WORKED IN CLASS *)
  apply le_n.  Qed.

Theorem test_le2 :
  3 <= 6.
Proof.
  (* WORKED IN CLASS *)
  apply le_S. apply le_S. apply le_S. apply le_n.  Qed.

Theorem test_le3 :
  (2 <= 1) -> 2 + 2 = 5.
Proof.
  (* WORKED IN CLASS *)
  intros H. inversion H. inversion H2.  Qed.

(** 「严格小于」关系 [n < m] 现在可以用 [le] 来定义。 *)

Definition lt (n m : nat) := le (S n) m.

Notation "n < m" := (lt n m).

(** [>=] 运算用 [<=] 来定义。 *)

Definition ge (m n : nat) : Prop := le n m.
Notation "m >= n" := (ge m n).

End Playground.

(** 从 [le] 的定义，我们可以勾勒 [destruct]、[inversion] 和
    [induction] 对提供形如 [le e1 e2] 证据的假设 [H] 的行为。
    做 [destruct H] 会生成两种情况。第一种情况 [e1 = e2]，它会在
    目标和语境中把 [e2] 的出现替换为 [e1]。第二种情况 [e2 = S n']，
    其中某个 [n'] 满足 [le e1 n']，它会把 [e2] 的出现替换为 [S n']。
    做 [inversion H] 会去掉不可能的情况，并把生成的等式加入语境
    以供进一步使用。做 [induction H] 则在第二种情况下加入归纳假设：
    当 [e2] 被替换为 [n'] 时目标成立。 *)

(** 下面是若干关于 [<=] 和 [<] 关系的事实，课程后面会用到。
    这些证明是很好的练习。 *)

(** **** Exercise: 3 stars, standard, especially useful (le_facts) *)
Lemma le_trans : forall m n o, m <= n -> n <= o -> m <= o.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem O_le_n : forall n,
  0 <= n.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem n_le_m__Sn_le_Sm : forall n m,
  n <= m -> S n <= S m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem Sn_le_Sm__n_le_m : forall n m,
  S n <= S m -> n <= m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem le_plus_l : forall a b,
  a <= a + b.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, especially useful (plus_le_facts1) *)

Theorem plus_le : forall n1 n2 m,
  n1 + n2 <= m ->
  n1 <= m /\ n2 <= m.
Proof.
 (* FILL IN HERE *) Admitted.

Theorem plus_le_cases : forall n m p q,
  n + m <= p + q -> n <= p \/ m <= q.
  (** 提示：对 [n] 归纳可能最容易证明。 *)
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, especially useful (plus_le_facts2) *)

Theorem plus_le_compat_l : forall n m p,
  n <= m ->
  p + n <= p + m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem plus_le_compat_r : forall n m p,
  n <= m ->
  n + p <= m + p.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem le_plus_trans : forall n m p,
  n <= m ->
  n <= m + p.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (lt_facts) *)
Theorem lt_ge_cases : forall n m,
  n < m \/ n >= m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem n_lt_m__n_le_m : forall n m,
  n < m ->
  n <= m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem plus_lt : forall n1 n2 m,
  n1 + n2 < m ->
  n1 < m /\ n2 < m.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 4 stars, standard, optional (leb_le) *)
Theorem leb_sound : forall n m,
  n <=? m = true -> n <= m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem leb_complete : forall n m,
  n <= m ->
  n <=? m = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** 提示：下面两个无需使用 [induction] 即可轻易证明。 *)

Theorem leb_iff : forall n m,
  n <=? m = true <-> n <= m.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem leb_true_trans : forall n m o,
  n <=? m = true -> m <=? o = true -> n <=? o = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

Module R.

(** **** Exercise: 3 stars, standard, especially useful (R_provability)

    我们可以与二元关系完全相同的方式定义三元关系、四元关系等。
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

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_R_provability : option (nat*string) := None.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (R_fact)

    上面的关系 [R] 实际上编码了一个熟悉的函数。
    弄清是哪个函数；然后在 Rocq 中陈述并证明这个等价性。 *)

Definition fR : nat -> nat -> nat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem R_equiv_fR : forall m n o, R m n o <-> fR m n = o.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

End R.

(** **** Exercise: 4 stars, advanced (subsequence)

    若第一个列表的所有元素都以相同顺序出现在第二个列表中（其间
    可能夹有额外元素），则称一个列表是另一个列表的【子序列|
    Subsequence】。例如，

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
      正确的做法有多种。你应确保你的定义在上面所有正面和反面
      示例上行为正确，但无需形式化地证明这一点。

    - 证明 [subseq_refl]：子序列是自反的，即任何列表是其自身的
      子序列。

    - 证明 [subseq_app]：对任意列表 [l1]、[l2] 和 [l3]，若 [l1]
      是 [l2] 的子序列，则 [l1] 也是 [l2 ++ l3] 的子序列。

    - （更难）证明 [subseq_trans]：子序列是传递的，即若 [l1] 是
      [l2] 的子序列且 [l2] 是 [l3] 的子序列，则 [l1] 是 [l3] 的
      子序列。 *)

Inductive subseq : list nat -> list nat -> Prop :=
(* FILL IN HERE *)
.

Theorem subseq_refl : forall (l : list nat), subseq l l.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem subseq_app : forall (l1 l2 l3 : list nat),
  subseq l1 l2 ->
  subseq l1 (l2 ++ l3).
Proof.
  (* FILL IN HERE *) Admitted.

Theorem subseq_trans : forall (l1 l2 l3 : list nat),
  subseq l1 l2 ->
  subseq l2 l3 ->
  subseq l1 l3.
Proof.
  (* 提示：注意你在对什么做归纳，以及还有哪些东西需要泛化…… *)
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (R_provability2)

    假设我们给 Rocq 如下定义：

    Inductive R : nat -> list nat -> Prop :=
      | c1                    : R 0     []
      | c2 n l (H: R n     l) : R (S n) (n :: l)
      | c3 n l (H: R (S n) l) : R n     l.

    下列命题哪些是可证的？

    - [R 2 [1;0]]
    - [R 1 [1;2;1;0]]
    - [R 6 [3;2;1;0]]  *)

(* FILL IN HERE

    [] *)

(** **** Exercise: 2 stars, standard, optional (total_relation)

    定义一个归纳的二元关系 [total_relation]，它在每一对自然数
    之间都成立。 *)

Inductive total_relation : nat -> nat -> Prop :=
  (* FILL IN HERE *)
.

Theorem total_relation_is_total : forall n m, total_relation n m.
  Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (empty_relation)

    定义一个归纳的二元关系 [empty_relation]（定义在数上），它
    永不成立。 *)

Inductive empty_relation : nat -> nat -> Prop :=
  (* FILL IN HERE *)
.

Theorem empty_relation_is_empty : forall n m, ~ empty_relation n m.
  Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 案例研究：正则表达式 *)

(** 上面的许多示例都很简单，就 [ev] 的性质而言甚至有点人为设计。
    为更好体会归纳定义命题的威力，现在展示如何用它们建模
    计算机科学中的一个经典概念：【正则表达式|Regular
    Expressions】。 *)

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
    表达式描述字符取自 [T] 的字符串。本练习把字符串表示为
    元素取自 [T] 的【列表|List】。 *)

(** （技术性旁注：我们与标准做法略有不同，不要求类型 [T]
    有限。这会导致有所不同的正则表达式理论，但就当前目的而言
    这一差异并不显著。） *)

(** 我们通过定义正则表达式何时【匹配|Match】某个字符串，把正则
    表达式与字符串联系起来。

    非形式化地看起来如下：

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

(** 我们可以把这一直觉很容易地翻译成一组规则，其中我们写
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
    代替 [exp_match s re]。（在定义 [Inductive] 之前「预留」该记号，
    我们就能在定义中使用它。） *)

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
    我们只是恰好没有包含任何会产生 [EmptySet] 匹配某字符串这一
    效果的规则。

    其次，我们为 [Union] 和 [Star] 给出的直觉各自对应两个构造子：
    [MUnionL] / [MUnionR]，以及 [MStar0] / [MStarApp]。结果在逻辑上
    等价于原来的直觉，但在 Rocq 中使用更方便：[exp_match] 的递归出现
    被作为构造子的直接实参给出，使得对证据做归纳更容易。
    （下面的 [exp_match_ex1] 和 [exp_match_ex2] 练习要求你证明，
    归纳声明中给出的构造子与对直觉更字面的转录所产生的构造子
    确实等价。）

    用几个示例来说明这些规则。 *)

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

(** （注意最后一个示例如何把 [MApp] 直接应用于字符串 [[1]]。
    由于目标提到的是 [[1; 2]] 而非 [[1] ++ [2]]，Rocq 无法自己
    想出如何拆分该字符串。）

    使用 [inversion]，我们还可以表明某些字符串【不】匹配正则
    表达式： *)

Example reg_exp_ex3 : ~ ([1; 2] =~ Char 1).
Proof.
  intros H. inversion H.
Qed.

(** 我们可以定义辅助函数来书写正则表达式。[reg_exp_of_list] 函数
    构造一个恰好匹配其作为实参收到的字符串的正则表达式： *)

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

(** **** Exercise: 3 stars, standard (exp_match_ex1)

    下面的引理表明，本章开头给出的关于匹配的直觉可以从形式化的
    归纳定义得到。 *)

Lemma EmptySet_is_empty : forall T (s : list T),
  ~ (s =~ EmptySet).
Proof.
  (* FILL IN HERE *) Admitted.

Lemma MUnion' : forall T (s : list T) (re1 re2 : reg_exp T),
  s =~ re1 \/ s =~ re2 ->
  s =~ Union re1 re2.
Proof.
  (* FILL IN HERE *) Admitted.

(** 下一个引理用 [Poly] 章的 [fold] 函数来陈述：若
    [ss : list (list T)] 表示一串字符串 [s1, ..., sn]，则
    [fold app ss []] 是把它们全部连接在一起的结果。 *)

Lemma MStar' : forall T (ss : list (list T)) (re : reg_exp T),
  (forall s, In s ss -> s =~ re) ->
  fold app ss [] =~ Star re.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (EmptyStr_not_needed)

    事实上 [EmptyStr] 构造子并非必需，因为匹配空字符串的正则
   表达式也可以从 [Star] 和 [EmptySet] 定义： *)
Definition EmptyStr' {T:Type} := @Star T (EmptySet).

(** 陈述并证明这个 [EmptyStr'] 定义恰好匹配与 [EmptyStr] 构造子
   相同的字符串。 *)

(* FILL IN HERE

    [] *)

(** 由于 [exp_match] 的定义具有递归结构，我们或许会预期，
    涉及正则表达式的证明常常需要对证据做归纳。 *)

(** 例如，假设要证下面这个直观事实（它在本简单设定中成立）：
    若字符串 [s] 被正则表达式 [re] 匹配，
    则 [s] 的所有元素必定作为字符字面量出现在 [re] 的某处。

    要把它写成定理，先定义函数 [re_chars]，列出正则表达式中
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
  (* WORKED IN CLASS *)
  - (* MEmpty *)
    simpl in Hin. destruct Hin.
  - (* MChar *)
    simpl. simpl in Hin.
    apply Hin.
  - (* MApp *)
    simpl.

(** 在 [MApp] 情况下发生了有趣的事情。我们得到【两个】归纳假设：
    一个适用于 [x] 出现在 [s1]（被 [re1] 匹配）中时，另一个适用于
    [x] 出现在 [s2]（被 [re2] 匹配）中时。 *)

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

(** 这里又得到两个归纳假设。它们说明为何要对 [exp_match] 的证据
    做归纳，而非对正则表达式 [re] 做归纳：后者只为匹配 [re] 的字符串
    提供归纳假设，那将使我们无法论证 [In x s2] 的情况，
    其中 [s2] 只匹配 [Star re] 而非 [re]。 *)

    rewrite In_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    + (* In x s1 *)
      apply (IH1 Hin).
    + (* In x s2 *)
      apply (IH2 Hin).
Qed.

(** **** Exercise: 4 stars, standard (re_not_empty)

    写一个递归函数 [re_not_empty]，测试正则表达式是否匹配某个
    字符串。证明你的函数是正确的。 *)

Fixpoint re_not_empty {T : Type} (re : reg_exp T) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Lemma re_not_empty_correct : forall T (re : reg_exp T),
  (exists s, s =~ re) <-> re_not_empty re = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** [remember] 策略 *)

(** [induction] 策略一个可能令人困惑的特点是，它会让你试图对一个
    不够一般的项做归纳。其效果是丢失信息（很像没有 [eqn:] 子句的
    [destruct] 所能做的那样），并让你无法完成证明。示例如下： *)

Lemma star_app: forall T (s1 s2 : list T) (re : reg_exp T),
  s1 =~ Star re ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.
Proof.
  intros T s1 s2 re H1.

(** 现在，仅对 [H1] 做 [inversion] 在递归情况下走不了多远。
    （试试看！）所以我们需要归纳（对证据）。下面是天真的首次
    尝试。 *)

  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2].

(** 但现在，尽管得到七种情况（正如 [exp_match] 定义所预期），
    我们从 [H1] 丢掉了一条关键信息：
    [s1] 匹配了形如 [Star re] 的东西。这意味着必须为该定义的
    【所有】七个构造子给出证明，尽管除两个
    （[MStar0] 和 [MStarApp]）外其余都是矛盾的。
    我们仍能让证明对少数几个构造子通过，比如 [MEmpty]…… *)

  - (* MEmpty *)
    simpl. intros H. apply H.

(** ……但大多数情况会卡住。例如对 [MChar]，我们必须表明

      s2     =~ Char x' ->
      x'::s2 =~ Char x'

    这显然不可能。 *)

  - (* MChar. *) intros H. simpl. (* Stuck... *)
Abort.

(** 问题是：对 Prop 假设做 [induction]，只对「完全一般」的假设
    才正常工作，即其中所有实参都只是变量，而非像 [Star re]
    这样更具体的表达式。

    （就此而言，对证据的 [induction] 行为更像没有 [eqn:] 的
    [destruct]，而非 [inversion]。）

    解决这个问题的一种可能但笨拙的办法是，通过向引理添加显式的
    等式假设，对有问题的表达式做「手动泛化」： *)

Lemma star_app: forall T (s1 s2 : list T) (re re' : reg_exp T),
  re' = Star re ->
  s1 =~ re' ->
  s2 =~ Star re ->
  s1 ++ s2 =~ Star re.

(** 现在可以直接对证据做归纳来继续：第一个假设的实参
    足够一般，因此可通过反演语境中的 [re' = Star re] 等式
    消解大多数情况。

    这可行，但让引理的陈述有点丑。幸运的是，有更好的办法…… *)
Abort.

(** 策略 [remember e as x eqn:Eq] 让 Rocq (1) 把表达式 [e] 的
    所有出现替换为变量 [x]，(2) 把等式 [Eq : x = e] 加入语境。
    下面是我们如何用它来表明上述结果： *)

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

(** 注意 [MStarApp] 情况下的归纳假设 [IH2] 提到了一个额外前提
    [Star re'' = Star re]，它来自 [remember] 生成的等式。 *)
Qed.

(** **** Exercise: 4 stars, standard, optional (exp_match_ex2) *)

(** 下面的 [MStar''] 引理（与其逆命题，即上面的 [MStar'] 练习
    结合）表明，我们为 [Star] 给出的 [exp_match] 定义等价于
    先前给出的非形式化定义。 *)

Lemma MStar'' : forall T (s : list T) (re : reg_exp T),
  s =~ Star re ->
  exists ss : list (list T),
    s = fold app ss []
    /\ forall s', In s' ss -> s' =~ re.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 「弱」抽泵引理 *)

(** 正则表达式理论中最早真正有趣的定理之一，是所谓的【抽泵引理|
    Pumping Lemma】。非形式化地说：任何足够长的、匹配正则表达式
    [re] 的字符串 [s]，都可通过把 [s] 的某个中间部分重复任意多次
    来「抽泵」，从而产生同样匹配 [re] 的新字符串。为简单起见，
    本练习的定理比自动机理论课上通常陈述的稍弱，故名
    [weak_pumping]。更强的版本见下文。

    要开始，先得定义「足够长」。由于工作在构造性逻辑中，
    实际需要能对每个正则表达式 [re]【计算】出保证「可抽泵」的
    最小字符串长度。 *)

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

(** 在下面证明抽泵引理时，你可能会发现这些关于抽泵常数的引理
    很有用。 *)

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

(** 接下来，定义一个把字符串重复（自身追加）若干次的辅助函数
    会很有用。 *)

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

(** （弱）抽泵引理说的是：若 [s =~ re] 且 [s] 的长度至少为
    [re] 的抽泵常数，则 [s] 可拆成三个子串 [s1 ++ s2 ++ s3]，
    使得 [s2] 可重复任意多次，而结果与 [s1] 和 [s3] 组合后
    仍匹配 [re]。又因保证 [s2] 非空，这给了我们一种
    （构造性的！）方法来生成任意长的、匹配 [re] 的字符串。 *)

(** 这个证明相当长，所以为使其更易处理，我们把它拆成若干子证明，
    再组装起来证明主引理。

    你的工作是完成辅助引理的证明；主引理依赖它们。本章前面可选
    练习中的一些关于 [le] 的引理在这里可能有用，特别是
    [lt_ge_cases] 和 [plus_le]。 *)

(** **** Exercise: 2 stars, standard (weak_pumping_char) *)
Lemma weak_pumping_char : forall (T : Type) (x : T),
  pumping_constant (Char x) <= length [x] ->
  exists s1 s2 s3 : list T,
    [x] = s1 ++ s2 ++ s3 /\
    s2 <> [ ] /\
    (forall m : nat, s1 ++ napp m s2 ++ s3 =~ Char x).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (weak_pumping_app) *)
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
    (* FILL IN HERE *) admit.
  }
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (weak_pumping_union_l) *)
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
    (* FILL IN HERE *) admit.
  }
  (* FILL IN HERE *) Admitted.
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
  (* FILL IN HERE *) Admitted.

(** **** Exercise: 2 stars, standard, optional (weak_pumping_star_zero) *)
Lemma weak_pumping_star_zero : forall T (re : reg_exp T),
  pumping_constant (Star re) <= @length T [] ->
  exists s1 s2 s3 : list T,
    [ ] = s1 ++ s2 ++ s3 /\
    s2 <> [ ] /\
    (forall m : nat, s1 ++ napp m s2 ++ s3 =~ Star re).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 4 stars, standard, optional (weak_pumping_star_app)

    （这里你可能也需要 [plus_le_cases] 引理。） *)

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
    - (* FILL IN HERE *) admit.
    - (* FILL IN HERE *) admit.
  }
  (* FILL IN HERE *) Admitted.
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

(** **** Exercise: 5 stars, advanced, optional (pumping)

    下面是通常版本的抽泵引理。除要求 [s2 <> []] 外，它还把结果
    加强为包含 [length s1 + length s2 <= pumping_constant
    re] 这一断言。 *)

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
  (* FILL IN HERE *) Admitted.

End Pumping.
(** [] *)

(* ################################################################# *)
(** * 案例研究：改进反射 *)

(** 我们在 [Logic] 章中见过，有时需要把布尔计算与
    [Prop] 中的陈述联系起来。但像那里那样执行这种转换可能导致
    繁琐的证明脚本。考虑下面定理的证明： *)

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

(** 在 [destruct] 后的第一个分支中，我们显式地把 [eqb_eq]
    引理应用于对 [n =? m] 做 destruct 所生成的等式，把假设
    [n =? m = true] 转换为假设 [n = m]；然后我们不得不用该假设
    [rewrite] 来完成该情况。 *)

(** 我们可以通过定义一个归纳命题来简化这类推理，该命题为
    [n =? m] 产生更好的【分类讨论原理|Case Analysis Principle】。
    它不生成假设 [(n =? m) = true]（通常需要一些加工才能使用），
    而是直接给出我们真正需要的假设：[n = m]。

    沿用 [Logic] 中引入的术语，我们称它为「数上相等的
    反射原理」，并说布尔值 [n =? m]【反映|Reflect】于命题
    [n = m]。 *)

Inductive reflect (P : Prop) : bool -> Prop :=
  | ReflectT (H :   P) : reflect P true
  | ReflectF (H : ~ P) : reflect P false.

(** [reflect] 性质接受两个实参：一个命题 [P] 和一个布尔值
    [b]。它表明性质 [P]【反映】（直观地说，等价于）布尔值 [b]：
    也就是说，[P] 成立当且仅当 [b = true]。

    为了看清这一点，注意根据定义，产生 [reflect P true] 证据的
    唯一方式是表明 [P] 然后使用 [ReflectT] 构造子。若反转这个
    陈述，这意味着我们可以从 [reflect P true] 的证明中提取 [P]
    的证据。

    类似地，表明 [reflect P false] 的唯一方式是用 [ReflectF]
    构造子给 [~ P] 的证据打上标记。 *)

(** 要把这些观察付诸使用，我们先证明陈述 [P <-> b = true] 与
    [reflect P b] 确实等价。首先，从左到右的蕴含： *)

Theorem iff_reflect : forall P b, (P <-> b = true) -> reflect P b.
Proof.
  (* WORKED IN CLASS *)
  intros P b H. destruct b eqn:Eb.
  - apply ReflectT. rewrite H. reflexivity.
  - apply ReflectF. rewrite H. intros H'. discriminate.
Qed.

(** 现在你来证明从右到左的蕴含： *)

(** **** Exercise: 2 stars, standard, especially useful (reflect_iff) *)
Theorem reflect_iff : forall P b, reflect P b -> (P <-> b = true).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 我们可以把 [reflect] 看作通常「当且仅当」联结词的一个变体。
    [reflect] 的优点是：destruct 形如 [reflect P b] 的假设或引理，
    可对 [b] 分类讨论，【同时】在两个分支中生成适当假设
    （第一个子目标中是 [P]，第二个中是 [~ P]）。 *)

(** 让我们用 [reflect] 为 [filter_not_empty_In] 产生更流畅的证明。

    我们先把 [eqb_eq] 引理改写成 [reflect] 的形式： *)

Lemma eqb_spec : forall n m, reflect (n = m) (n =? m).
Proof.
  intros n m. apply iff_reflect. rewrite eqb_eq. reflexivity.
Qed.

(** [filter_not_empty_In] 的证明现在如下。注意该定理先前证明中
    对 [destruct] 和 [rewrite] 的调用在这里如何合并为一次对
    [destruct] 的调用。 *)

(** （为看清这一点，用 Rocq 执行 [filter_not_empty_In] 的
    两个证明，并观察 [destruct] 第一种情况开始时证明状态的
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

(** **** Exercise: 3 stars, standard, especially useful (eqb_spec_practice)

    如上使用 [eqb_spec] 来证明以下内容： *)

Fixpoint count n l :=
  match l with
  | [] => 0
  | m :: l' => (if n =? m then 1 else 0) + count n l'
  end.

Theorem eqb_spec_practice : forall n l,
  count n l = 0 -> ~(In n l).
Proof.
  intros n l Hcount. induction l as [| m l' IHl'].
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 这个小示例表明反射给我们带来了便利上的一点收益；在更大的
    开发中，一致地使用 [reflect] 往往能带来明显更短、更清晰的
    证明脚本。我们将在后续各章以及《程序语言基础》中看到更多
    示例。

    这种使用 [reflect] 的方式由【SSReflect】推广，它是一个 Rocq
    库，曾用于形式化数学中的重要结果，包括四色定理和
    Feit-Thompson 定理。SSReflect 这个名字代表【小规模反射|
    Small-Scale Reflection】，即普遍使用反射，通过把小的证明步骤
    变成布尔计算来简化它们。 *)

(* ################################################################# *)
(** * 附加练习 *)

(** **** Exercise: 3 stars, standard, especially useful (nostutter_defn)

    形式化性质的归纳定义是你在本课程中需要的重要技能。试着在
    没有任何帮助的情况下解决这个练习。

    我们说一个列表「结巴」，若它连续重复同一元素。（这不同于
    不含重复元素：序列 [[1;4;1]] 有两个元素 [1] 的出现，但不
    结巴。）性质 [nostutter mylist] 意味着 [mylist] 不结巴。
    为 [nostutter] 形式化一个归纳定义。 *)

Inductive nostutter {X:Type} : list X -> Prop :=
 (* FILL IN HERE *)
.
(** 确保这些测试都成功，但若给出的证明对你不适用，可以随意修改
    （注释中的）建议证明。你的定义可能与我们的不同却仍然正确，
    这时示例可能需要不同的证明。（你会注意到建议证明使用了若干
    我们尚未讨论的策略，以使它们对 [nostutter] 的不同可能定义方式
    更稳健。你大概可以直接取消注释照原样使用，但你也可以用更
    基本的策略证明每个示例。） *)

Example test_nostutter_1: nostutter [3;1;4;1;5;6].
(* FILL IN HERE *) Admitted.
(*
  Proof. repeat constructor; apply eqb_neq; auto.
  Qed.
*)

Example test_nostutter_2:  nostutter (@nil nat).
(* FILL IN HERE *) Admitted.
(*
  Proof. repeat constructor; apply eqb_neq; auto.
  Qed.
*)

Example test_nostutter_3:  nostutter [5].
(* FILL IN HERE *) Admitted.
(*
  Proof. repeat constructor; auto. Qed.
*)

Example test_nostutter_4:      not (nostutter [3;1;1;4]).
(* FILL IN HERE *) Admitted.
(*
  Proof. intro.
  repeat match goal with
    h: nostutter _ |- _ => inversion h; clear h; subst
  end.
  contradiction; auto. Qed.
*)

(* Do not modify the following line: *)
Definition manual_grade_for_nostutter : option (nat*string) := None.
(** [] *)

(** **** Exercise: 4 stars, advanced (filter_challenge)

    让我们证明 [Poly] 章中我们对 [filter] 的定义符合一个抽象
    规约。下面是用英语非形式化写出的规约：

    若列表 [l] 包含与 [l1] 和 [l2] 完全相同的元素，顺序也与
    [l1] 和 [l2] 相同（但可能交错），则称 [l] 是 [l1] 和 [l2]
    的「保序合并」。例如，

    [1;4;6;2;3]

    是

    [1;6;2]

    与

    [4;3].

    的保序合并。现在设有集合 [X]、函数 [test: X->bool]
    和类型为 [list X] 的列表 [l]。再设 [l] 是两个列表 [l1]
    与 [l2] 的保序合并，使得 [l1] 中每一项都满足 [test]，
    而 [l2] 中没有一项满足 test。则 [filter test l = l1]。

    首先定义一个列表是另两个的合并意味着什么。用归纳关系来做，
    不要用 [Fixpoint]。 *)

Inductive merge {X:Type} : list X -> list X -> list X -> Prop :=
(* FILL IN HERE *)
.

Theorem merge_filter : forall (X : Set) (test: X->bool) (l l1 l2 : list X),
  merge l1 l2 l ->
  All (fun n => test n = true) l1 ->
  All (fun n => test n = false) l2 ->
  filter test l = l1.
Proof.
  (* FILL IN HERE *) Admitted.

(* FILL IN HERE *)

(** [] *)

(** **** Exercise: 5 stars, advanced, optional (filter_challenge_2)

    刻画 [filter] 行为的另一种方式是这样的：在 [l] 的所有满足
    [test] 对其所有成员求值为 [true] 的子序列中，[filter test l]
    是最长的。形式化这一断言并证明它。 *)

(* FILL IN HERE

    [] *)

(** **** Exercise: 4 stars, standard, optional (palindromes)

    【回文|Palindrome】是正读反读都相同的序列。

    - 在 [list X] 上定义一个归纳命题 [pal]，刻画何为回文。
      （提示：你需要三种情况。

    - 证明 ([pal_app_rev])：

       forall l, pal (l ++ rev l).

    - 证明 ([pal_rev])：

       forall l, pal l -> l = rev l.

    作为额外加分，试着用该类型只有【单个】构造子的替代定义
    来证明相同定理：

        forall l, l = rev l -> pal l
*)

Inductive pal {X:Type} : list X -> Prop :=
(* FILL IN HERE *)
.

Theorem pal_app_rev : forall (X:Type) (l : list X),
  pal (l ++ (rev l)).
Proof.
  (* FILL IN HERE *) Admitted.

Theorem pal_rev : forall (X:Type) (l: list X) , pal l -> l = rev l.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 5 stars, standard, optional (palindrome_converse)

    再次地，逆方向因缺乏证据而显著更难。用你在上一练习中对
    [pal] 的定义，证明

     forall l, l = rev l -> pal l.
*)

Theorem palindrome_converse: forall {X: Type} (l: list X),
    l = rev l -> pal l.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 4 stars, advanced, optional (NoDup)

    回顾 [Logic] 章中 [In] 性质的定义，它断言值 [x] 至少
    在列表 [l] 中出现一次： *)

Module RecallIn.
   Fixpoint In (A : Type) (x : A) (l : list A) : Prop :=
     match l with
     | [] => False
     | x' :: l' => x' = x \/ In A x l'
     end.
End RecallIn.

(** 你的第一个任务是用 [In] 定义命题 [disjoint X l1 l2]，它应
    恰好在 [l1] 和 [l2] 是没有公共元素的列表（元素类型为 X）
    时可证。 *)

(* FILL IN HERE *)

(** 接着，用 [In] 定义归纳命题 [NoDup X l]，它应恰好在 [l] 是
    每个成员都互不相同的列表（元素类型为 [X]）时可证。例如，
    [NoDup nat [1;2;3;4]] 和 [NoDup bool []] 应可证，而
    [NoDup nat [1;2;1]] 和 [NoDup bool [true;true]] 不应可证。 *)

(* FILL IN HERE *)

(** 最后，陈述并证明一个或多个联系 [disjoint]、[NoDup] 和
    [++]（列表追加）的有趣定理。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_NoDup_disjoint_etc : option (nat*string) := None.
(** [] *)

(** **** Exercise: 5 stars, advanced, optional (pigeonhole_principle)

    【鸽巢原理|Pigeonhole Principle】陈述了关于计数的一个基本事实：
    若把超过 [n] 个物品分配进 [n] 个鸽巢，则某个鸽巢必定至少
    含有两个物品。常见的情形是：这个关于数的看似平凡的事实，
    需要非平凡的机器来证明。而我们现在已经有足够的了…… *)

(** 先证明一个简单而有用的引理。 *)

Lemma in_split : forall (X:Type) (x:X) (l:list X),
  In x l ->
  exists l1 l2, l = l1 ++ x :: l2.
Proof.
  (* FILL IN HERE *) Admitted.

(** 现在定义性质 [repeats]，使得 [repeats X l] 断言 [l] 至少
    包含一个重复元素（类型为 [X]）。 *)

Inductive repeats {X:Type} : list X -> Prop :=
  (* FILL IN HERE *)
.

(* Do not modify the following line: *)
Definition manual_grade_for_check_repeats : option (nat*string) := None.

(** 现在，下面是形式化鸽巢原理的一种方式。假设列表 [l2] 表示
    鸽巢标签的列表，列表 [l1] 表示分配给一组物品的标签。若物品
    比标签多，则至少两个物品必须有相同标签，即列表 [l1] 必须
    包含重复。

    若你用 [excluded_middle] 假设表明 [In] 是可判定的，即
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
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 扩展练习：经验证的正则表达式匹配器 *)

(** 我们现已在正则表达式和多态列表上定义了匹配关系。我们可以用
    这样的定义来手工证明给定正则表达式匹配给定字符串，
    但它没有给出可运行的程序来自动判定匹配。

    有理由希望：能把构造匹配关系证据的归纳规则，译成一个
    递归函数的分支。该函数通过对给定正则表达式递归来反映该关系。
    但定义这样的函数似乎并不直接：给定正则表达式是 Rocq 认可的
    递归变量。结果，Rocq 不会接受该函数总是终止。

    深度优化的正则匹配器，把给定正则表达式翻译成状态机，
    再判定状态机是否接受给定字符串。不过正则匹配也可以用一个
    纯粹在字符串和正则表达式上操作的算法实现，无需定义和维护
    额外数据类型（如状态机）。我们将实现这样一个算法，并验证其
    值反映匹配关系。 *)

(** 我们将实现一个正则表达式匹配器，匹配表示为 ASCII 字符列表
    的字符串： *)
From Stdlib Require Import Strings.Ascii.

Definition string := list ascii.

(** Rocq 标准库包含 ASCII 字符串的一个不同的归纳定义。然而，我们将
    使用上面把字符串定义为 ASCII 字符列表的方式，以便应用已有的
    匹配关系定义。

    我们也可以在多态列表而非专门在 ASCII 字符列表上定义正则匹配器。
    我们将实现的匹配算法需要能够测试给定列表中元素的相等性，因此
    需要给定一个相等性测试函数。把为此设定的定义、定理和
    证明泛化有点繁琐，但可行。 *)

(** 正则匹配器的正确性证明将结合正则匹配函数的性质与 [match]
    关系中不依赖于匹配函数的性质。我们现在就先证明后一类性质。
    其中大多数有直接的证明，已提供给你，尽管有少数关键引理留给
    你证明。 *)

(** 每个可证的 [Prop] 都等价于 [True]。 *)
Lemma provable_equiv_true : forall (P : Prop), P -> (P <-> True).
Proof.
  intros.
  split.
  - intros. constructor.
  - intros _. apply H.
Qed.

(** 每个其否定可证的 [Prop] 都等价于 [False]。 *)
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

(** **** Exercise: 3 stars, standard, optional (app_ne)

    [App re0 re1] 匹配 [a::s] 当且仅当 [re0] 匹配空字符串且
    [a::s] 匹配 [re1]，或 [s=s0++s1]，其中 [a::s0] 匹配 [re0]
    且 [s1] 匹配 [re1]。

    尽管这是纯粹关于匹配关系的性质，它却是我们正则匹配器设计背后
    的关键观察。所以 (1) 花时间理解它，(2) 证明它，(3) 留意你稍后
    将如何使用它。 *)
Lemma app_ne : forall (a : ascii) s re0 re1,
  a :: s =~ (App re0 re1) <->
  ([ ] =~ re0 /\ a :: s =~ re1) \/
  exists s0 s1, s = s0 ++ s1 /\ a :: s0 =~ re0 /\ s1 =~ re1.
Proof.
  (* FILL IN HERE *) Admitted.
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

(** **** Exercise: 3 stars, standard, optional (star_ne)

    [a::s] 被 [Star re] 匹配当且仅当 [s = s0 ++ s1]，其中
    [a::s0] 被 [re] 匹配且 [s1] 被 [Star re] 匹配。与 [app_ne]
    一样，这一观察很关键，所以要理解它、证明它并记住它。

    提示：你需要做归纳。有不少合理的 [Prop] 候选可以通过归纳
    证明。唯一可行的做法是把 [iff] 拆成两个蕴含，并对
    [a :: s =~ Star re] 的证据做归纳来证明其中一个。另一个蕴含
    可以不用归纳证明。

    为了用归纳证明正确的性质，你需要用 [remember] 策略把
    [a :: s =~ Star re] 改述为关于一般变量的 [Prop]。 *)

Lemma star_ne : forall (a : ascii) s re,
  a :: s =~ Star re <->
  exists s0 s1, s = s0 ++ s1 /\ a :: s0 =~ re /\ s1 =~ Star re.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 我们的正则匹配器定义将包含两个 fixpoint 函数。第一个函数，
    给定正则表达式 [re]，将求值为一个反映 [re] 是否匹配空字符串
    的值。该函数将满足如下性质： *)
Definition refl_matches_eps m :=
  forall re : reg_exp ascii, reflect ([ ] =~ re) (m re).

(** **** Exercise: 2 stars, standard, optional (match_eps)

    补全 [match_eps] 的定义，使其测试给定正则表达式是否匹配
    空字符串： *)
Fixpoint match_eps (re: reg_exp ascii) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (match_eps_refl)

    现在，证明 [match_eps] 确实测试给定正则表达式是否匹配空
    字符串。（提示：你会想用反射引理 [ReflectT] 和 [ReflectF]。） *)
Lemma match_eps_refl : refl_matches_eps match_eps.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 我们将定义其他使用 [match_eps] 的函数。然而，在所有关于这些
    函数的证明中，你需要用到的 [match_eps] 的唯一性质是
    [match_eps_refl]。 *)

(** 我们的正则匹配器将执行的关键操作是迭代地构造一串正则导数。
    对每个字符 [a] 和正则表达式 [re]，[re] 在 [a] 上的导数是
    匹配被 [re] 匹配的、以 [a] 开头的所有字符串后缀的正则表达式。
    也就是说，若 [re'] 与 [re] 满足如下关系，则 [re'] 是 [re]
    在 [a] 上的导数： *)

Definition is_der re (a : ascii) re' :=
  forall s, a :: s =~ re <-> s =~ re'.

(** 若函数 [d] 在给定字符 [a] 和正则表达式 [re] 时求值为 [re]
    在 [a] 上的导数，则称 [d] 导出字符串。也就是说，[d] 满足
    如下性质： *)
Definition derives d := forall a re, is_der re a (d a re).

(** **** Exercise: 3 stars, standard, optional (derive)

    定义 [derive] 使其导出字符串。一种自然的实现在某些情况下
    使用 [match_eps] 来判定关键正则表达式是否匹配空字符串。 *)
Fixpoint derive (a : ascii) (re : reg_exp ascii) : reg_exp ascii
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.
(** [] *)

(** [derive] 函数应通过下列测试。每个测试在将由我们的正则匹配器
    求值的表达式与正则匹配器必须返回的最终值之间建立等式。每个
    测试都标注了它所反映的匹配事实。 *)
Example c := ascii_of_nat 99.
Example d := ascii_of_nat 100.

(** "c" =~ EmptySet: *)
Example test_der0 : match_eps (derive c (EmptySet)) = false.
Proof.
  (* FILL IN HERE *) Admitted.

(** "c" =~ Char c: *)
Example test_der1 : match_eps (derive c (Char c)) = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** "c" =~ Char d: *)
Example test_der2 : match_eps (derive c (Char d)) = false.
Proof.
  (* FILL IN HERE *) Admitted.

(** "c" =~ App (Char c) EmptyStr: *)
Example test_der3 : match_eps (derive c (App (Char c) EmptyStr)) = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** "c" =~ App EmptyStr (Char c): *)
Example test_der4 : match_eps (derive c (App EmptyStr (Char c))) = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** "c" =~ Star c: *)
Example test_der5 : match_eps (derive c (Star (Char c))) = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** "cd" =~ App (Char c) (Char d): *)
Example test_der6 :
  match_eps (derive d (derive c (App (Char c) (Char d)))) = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** "cd" =~ App (Char d) (Char c): *)
Example test_der7 :
  match_eps (derive d (derive c (App (Char d) (Char c)))) = false.
Proof.
  (* FILL IN HERE *) Admitted.

(** **** Exercise: 4 stars, standard, optional (derive_corr)

    证明 [derive] 事实上总是导出字符串。

    提示：一种证明对 [re] 做归纳，不过你需要通过泛化适当的项
    来仔细选择归纳所证明的性质。

    提示：若对 [derive] 的定义在特定正则表达式 [re] 上应用
    [match_eps]，自然的证明会对 [re] 应用 [match_eps_refl]
    并 destruct 其结果，生成带有 [re] 匹配或不匹配空字符串
    这一假设的分支。

    提示：用上面已证的引理可省下相当多工作。特别是，为证归纳的
    许多情况，可用上面的逻辑等价引理，把关于复杂正则表达式的
    [Prop]（如 [s =~ Union re0 re1]）重写为关于简单正则表达式的
    [Prop] 的布尔组合（如 [s =~ re0 \/ s =~ re1]）。
    然后可用 [intro] 和 [destruct] 自然地论证这些 [Prop]。 *)
Lemma derive_corr : derives derive.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 我们将用 [derive] 定义正则匹配器。然而，在所有关于匹配器
    性质的证明中，你需要用到的 [derive] 的唯一性质是
    [derive_corr]。 *)

(** 若函数 [m] 在给定字符串 [s] 和正则表达式 [re] 时求值为一个
    反映 [re] 是否匹配 [s] 的值，则称 [m]【匹配正则表达式】。
    也就是说，[m] 满足如下性质： *)
Definition matches_regex m : Prop :=
  forall (s : string) re, reflect (s =~ re) (m s re).

(** **** Exercise: 2 stars, standard, optional (regex_match)

    补全 [regex_match] 的定义，使其匹配正则表达式。 *)
Fixpoint regex_match (s : string) (re : reg_exp ascii) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (regex_match_correct)

    最后，证明 [regex_match] 事实上匹配正则表达式。

    提示：若对 [regex_match] 的定义在正则表达式 [re] 上应用
    [match_eps]，自然的证明会对 [re] 应用 [match_eps_refl]
    并 destruct 其结果，生成你可以假设 [re] 匹配或不匹配空
    字符串的分支。

    提示：若对 [regex_match] 的定义在字符 [x] 和正则表达式
    [re] 上应用 [derive]，自然的证明会对 [x] 和 [re] 应用
    [derive_corr]，从而在给定 [s =~ derive x re] 时证明
    [x :: s =~ re]，反之亦然。 *)
Theorem regex_match_correct : matches_regex regex_match.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* 2026-11-26 07:18 *)
