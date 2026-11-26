(** * Tactics: 更多基本策略 *)

(** 本章额外介绍了一些证明策略和手段，
    它们能用来证明更多关于函数式程序的有趣性质。

    我们会看到：
    - 如何在「【正向证明|Forward Proof】」和「【逆向证明|Backward Proof】」
      两种风格中使用辅助引理；
    - 如何对数据构造子论证，特别是利用它们单射且不交的事实；
    - 如何增强归纳假设，以及何时需要增强；
    - 还有通过分类讨论论证的更多细节。 *)

Set Warnings "-notation-overridden".
From LF Require Export Poly.

(* ################################################################# *)
(** * [apply] 策略 *)

(** 我们经常会遇到待证目标与语境中的前提或已证引理【刚好相同】的情况。 *)

Theorem silly1 : forall (n m : nat),
  n = m ->
  n = m.
Proof.
  intros n m eq.

(** 我们可以像之前那样用「[rewrite -> eq2.  reflexivity.]」来完成。
    不过如果我们使用 [apply] 策略，只需一步就能完成此证明： *)

  apply eq.  Qed.

(** [apply] 策略也可以配合【条件|Conditional】假设和引理来使用。
    若被应用的语句是蕴含式，其前提会被加入待证子目标列表。 *)

Theorem silly2 : forall (n m o p : nat),
  n = m ->
  (n = m -> [n;o] = [m;p]) ->
  [n;o] = [m;p].
Proof.
  intros n m o p eq1 eq2.
  apply eq2. apply eq1.  Qed.

(** 通常，当我们使用 [apply H] 时，语句 [H] 会以一个引入了某些
    【通用变量|Universal Variables】 的 [forall] 开始。

    在 Rocq 针对 [H] 的结论匹配当前目标时，它会尝试为这些变量查找适当的值。
    例如，在以下证明中执行 [apply eq2] 时，[eq2] 中的通用变量 [q]
    会以 [n] 实例化，而 [r] 会以 [m] 实例化。 *)

Theorem silly2a : forall (n m : nat),
  (n,n) = (m,m)  ->
  (forall (q r : nat), (q,q) = (r,r) -> [q] = [r]) ->
  [n] = [m].
Proof.
  intros n m eq1 eq2.
  apply eq2. apply eq1.  Qed.

(** **** Exercise: 2 stars, standard, optional (silly_ex)

    请只用 [intros] 和 [apply] 完成以下证明。 *)
Theorem silly_ex : forall p,
  (forall n, even n = true -> even (S n) = false) ->
  (forall n, even n = false -> odd n = true) ->
  even p = true ->
  odd (S p) = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 要使用 [apply] 策略，被应用的事实（的结论）必须精确匹配证明目标。
    例如，等式左右两边互换后，[apply] 就无法起效。 *)

Theorem silly3 : forall (n m : nat),
  n = m ->
  m = n.
Proof.
  intros n m H.

  (** 在这里，我们无法直接使用 [apply]... *)

  Fail apply H.

  (** ...不过我们可以用 [symmetry] 策略，它会交换证明目标中等式的左右两边。 *)

  symmetry. apply H.  Qed.

(** **** Exercise: 2 stars, standard (apply_exercise1)

    你可以将 [apply] 用于之前定义过的定理，而非只用于语境中的假设。
    使用 [Search] 从 [Lists] 中找出一个之前定义过的关于 [rev] 的定理。
    请将该定理用作本练习（相对较短）解答的一部分。你不需要 [induction]。 *)

Theorem rev_exercise1 : forall (l l' : list nat),
  l = rev l' ->
  l' = rev l.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (apply_rewrite)

    简述 [apply] 与 [rewrite] 策略之区别。哪些情况下二者均可有效应用？ *)

(* FILL IN HERE

    [] *)

(* ################################################################# *)
(** * [apply with] 策略 *)

(** 以下笨拙的示例在一行中使用了两次改写来将 [[a;b]] 变成 [[e;f]]。 *)

Example trans_eq_example : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  rewrite -> eq1. apply eq2. Qed.

(** 这种模式十分常见，因此我们希望一劳永逸地把它作为一条引理记录下来。
    即等式具有传递性。 *)

Theorem trans_eq : forall (X:Type) (x y z : X),
  x = y -> y = z -> x = z.
Proof.
  intros X x y z eq1 eq2. rewrite -> eq1. rewrite -> eq2.
  reflexivity.  Qed.

(** 现在，按理说我们应该可以用 [trans_eq] 来证明前面的示例了。
    然而，为此我们还需要稍微改进一下 [apply] 策略。 *)

Example trans_eq_example' : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.

(** 若此时只告诉 Rocq [apply trans_eq]，它会根据结论对目标的匹配，
    说 [X] 应当实例化为 [[nat]]、[n]
    实例化为 [[a,b]]、以及 [o] 实例化为 [[e,f]]。
    但匹配过程并没有为 [m] 确定实例：必须在 [apply] 调用后面加上
    「[with (m:=[c,d])]」来显式提供一个实例。 *)

  apply trans_eq with (y:=[c;d]).
  apply eq1. apply eq2.   Qed.

(** 实际上，[with]【子句|Clause】中并不需要 [y] 这个名字。
    Rocq 通常足够聪明，能判断出我们正在【实例化|Instantiation】哪个变量。
    我们也可以简单地写成 [apply trans_eq with [c;d]]。 *)

(** Rocq 还有一个【内置策略|Built-In Tactic】[transitivity]，
    它能达成与应用 [trans_eq] 相同的目的。该策略要求我们说明所需的实例化，
    就像 [apply with] 一样。 *)

Example trans_eq_example'' : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  transitivity [c;d].
  apply eq1. apply eq2.   Qed.

(** **** Exercise: 3 stars, standard, optional (trans_eq_exercise) *)
Example trans_eq_exercise : forall (n m o p : nat),
     m = (minustwo o) ->
     (n + p) = m ->
     (n + p) = (minustwo o).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * [injection] 与 [discriminate] 策略 *)

(** 回想自然数的定义：

     Inductive nat : Type :=
       | O
       | S (n : nat).

    从该定义中可观察到：所有数都是两种形式之一。
    要么是构造子 [O]，要么是把构造子 [S] 应用到另一个数上。
    不过这里还有无法直接看到的：
    自然数的定义中还蕴含了两个事实：

    - 构造子 [S] 是【单射|Injective】或【一一对应|One-to-One】的。
      即，如果 [S n = S m]，那么 [n = m] 必定成立。

    - 构造子 [O] 和 [S] 是【不相交|Disjoint】的。
      即，对于任何 [n]，[O] 都不等于 [S n]。 *)

(** 类似的原理同样适用于所有归纳定义的类型：
    所有构造子都是单射的，不同构造子构造出的值绝不可能相等。
    对于列表，[cons] 构造子是单射的，[nil] 不同于任何非空列表。
    对于布尔值，[true] 和 [false] 是不同的。
    （二者都不接受任何参数，所以既不在这边也不在那边。）
    其它归纳类型亦是如此。 *)

(** 我们可以使用在 [Basics.v] 中定义的 [pred] 函数来【证明】 [S] 的单射性。*)

Theorem S_injective : forall (n m : nat),
  S n = S m ->
  n = m.
Proof.
  intros n m H1.
  assert (H2: n = pred (S n)). { reflexivity. }
  rewrite H2. rewrite H1. simpl. reflexivity.
Qed.

(** 上面用到的 Rocq [assert] 策略会把给定的【假设|Hypothesis】
    添加到【语境|Context】中。
    但它首先要求你把该假设作为新的【目标|Goal】证明出来。

    这种处理【单射性|Injectivity】的技术，可以通过编写等价的 [pred]
    推广到任意构造子：编写一个能「撤销」一次构造子应用的函数。

    为此，Rocq 提供了更加简便的 [injection] 的策略，
    它能让我们利用任意构造子的单射性。下面是使用 [injection]
    对上述定理给出的另一种证明： *)

Theorem S_injective' : forall (n m : nat),
  S n = S m ->
  n = m.
Proof.
  intros n m H.

(** 在此编写 [injection H as Hmn]，可让 Rocq
    利用构造子的单射性，产生所有能从 [H] 推出的等式（本例中为 [n = m]）。
    每个这样的等式都作为假设（本例中为 [Hmn]）加入语境。 *)

  injection H as Hnm. apply Hnm.
Qed.

(** 下面是个更有趣的示例，展示 [injection] 如何一次直接得出多个等式。 *)

Theorem injection_ex1 : forall (n m o : nat),
  [n;m] = [o;o] ->
  n = m.
Proof.
  intros n m o H.
  (* WORKED IN CLASS *)
  injection H as H1 H2.
  rewrite H1. rewrite H2. reflexivity.
Qed.

(** **** Exercise: 3 stars, standard (injection_ex3) *)
Example injection_ex3 : forall (X : Type) (x y z : X) (l j : list X),
  x :: y :: l = z :: j ->
  j = z :: l ->
  x = y.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 构造子的单射性就讲到这里。那么不相交性呢？ *)

(** 【不相交性原理|Principle Of Disjointness】表明，
    以不同构造子开头的两个【项|Term】（如 [O] 与 [S]，或 [true] 与 [false]）
    永远不可能相等。只要处在某个语境中，
    并【假定|Assume】两个这样的项相等，
    就有理由得出任何想要的结论：这个假设本身就是荒谬的。 *)

(** [discriminate] 策略体现了这一原理。
    它用于涉及不同构造子间等式的假设（例如 [false = true]），
    并会立即解决当前目标。下面是几个示例： *)

Theorem discriminate_ex1 : forall (n m : nat),
  false = true ->
  n = m.
Proof.
  intros n m contra. discriminate contra. Qed.

Theorem discriminate_ex2 : forall (n : nat),
  S n = O ->
  2 + 2 = 5.
Proof.
  intros n contra. discriminate contra. Qed.

(** 这些示例都是【爆炸原理|Principle Of Explosion】的实例。
    该原理断言：【矛盾假设|Contradictory Hypothesis】可推出任何东西
    （即便是明显为假的东西！）。 *)

(** 如果你觉得爆炸原理令人困惑，请记住：
    这些证明【并不是】在表明该语句的结论成立。
    它们表明的是：若【前提|Premise】所描述的荒谬情况真的以某种方式成立，
    那么荒谬的结论也会成立。
    这只是因为我们会生活在一个每个语句都为真的不一致宇宙中。

    我们会在下一章中更详细地探讨爆炸原理。 *)

(** **** Exercise: 1 star, standard (discriminate_ex3) *)
Example discriminate_ex3 :
  forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = [] ->
    x = z.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 对于一个更有用的示例，可以用 [discriminate]
    在两种不同的自然数相等概念（[=] 和 [=?]）之间建立联系。 *)
Theorem eqb_0_l : forall n,
   0 =? n = true -> n = 0.
Proof.
  intros n.

(** 我们可以对 [n] 分类讨论来继续。第一种分类是平凡的。 *)

  destruct n as [| n'] eqn:E.
  - (* n = 0 *)
    intros H. reflexivity.

(** 然而，第二种情况看起来就没有那么简单：假设 [0 =? (S n') = true]，
    我们必须证明 [S n' = 0]！接下来的思路是观察到该假设本身就是荒谬的： *)

  - (* n = S n' *)
    simpl.

(** 若对这个假设使用 [discriminate]，
    Rocq 会确认当前目标不可行，并同时移除它，不再考虑。 *)

    intros H. discriminate H.
Qed.

(** 构造子的单射性能让我们论证 [forall (n m : nat), S n = S m -> n = m]。
    此蕴含式的逆形式是一个构造子和函数的更一般的实例。
    后面会发现它用起来很方便： *)

Theorem f_equal : forall (A B : Type) (f: A -> B) (x y: A),
  x = y -> f x = f y.
Proof. intros A B f x y eq. rewrite eq.  reflexivity.  Qed.

Theorem eq_implies_succ_equal : forall (n m : nat),
  n = m -> S n = S m.
Proof. intros n m H. apply f_equal. apply H. Qed.

(** 还有一个名为 [f_equal] 的策略可以直接证明这样的定理。
    给定形如 [f a1 ... an = g b1 ... bn] 的目标，
    [f_equal] 会产生形如 [f = g]、[a1 = b1]、...、[an = bn] 的【子目标|Subgoal】。
    所有足够简单的子目标（例如可立即由 [reflexivity] 证明的）
    都会被自动消除。 *)

Theorem eq_implies_succ_equal' : forall (n m : nat),
  n = m -> S n = S m.
Proof. intros n m H. f_equal. apply H. Qed.

(* ################################################################# *)
(** * 对假设使用策略 *)

(** 默认情况下，大部分策略会作用于目标公式并保持语境不变。
    但大部分策略还有对应的变体，可对语境中的语句做类似操作。

    例如，策略「[simpl in H]」会对语境中的假设 [H] 执行化简。 *)

Theorem S_inj : forall (n m : nat) (b : bool),
  ((S n) =? (S m)) = b  ->
  (n =? m) = b.
Proof.
  intros n m b H. simpl in H. apply H.  Qed.

(** 类似地，[apply L in H] 会针对语境中的假设 [H]
    匹配某些（形如 [X -> Y] 中的）条件语句 [L]。
    与一般的 [apply] 不同：它把匹配 [Y] 的目标改写为子目标 [X]；
    而 [apply L in H] 会针对 [X] 匹配 [H]，若成功，就将其替换为 [Y]。

    换言之，[apply L in H] 给了我们一种「正向推理」的方式：
    根据 [X -> Y] 和一个匹配 [X] 的假设，会产生一个匹配 [Y] 的假设。

    作为对比，[apply L] 是一种「反向推理」：它表示如果我们知道 [X -> Y]
    并且试图证明 [Y]，那么证明 [X] 就足够了。

    下面是前面证明的一种变体，它始终使用正向推理而非反向推理。 *)

Theorem silly4 : forall (n m p q : nat),
  (n = m -> p = q) ->
  m = n ->
  q = p.
Proof.
  intros n m p q EQ H.
  symmetry in H. apply EQ in H. symmetry in H.
  apply H.  Qed.

(** 正向推理从【给定】的东西开始（即前提、已证明的定理），
    根据它们迭代地刻画结论，直到抵达目标。
    反向推理从【目标】开始，
    迭代地推理蕴含目标的东西，直到抵达前提或已证明的定理。

    你在数学或计算机科学课上见过的非形式化证明可能倾向于正向推理。
    通常，Rocq 习惯上倾向于反向推理，但某些情况下正向推理更易思考。 *)

(* ################################################################# *)
(** * 特殊化归纳假设 *)

(** 另一个方便处理假设的策略是 [specialize]。
    它本质上只是 [assert] 和 [apply] 的组合，
    不过通常能提供一种相当顺滑的方式，将过于一般的假设固定下来。
    工作方式如下：

    若 [H] 是当前语境中的【量化假设|Quantified Hypothesis】，
    即 [H : forall (x:T), P]，则 [specialize H with (x := e)]
    会修改 [H]，使其看起来像是将 [P] 中的 [x] 替换为 [e]。

    例如： *)

Theorem specialize_example: forall n,
     (forall m, m*n = 0)
  -> n = 0.
Proof.
  intros n H.
  specialize H with (m := 1).
  rewrite mult_1_l in H.
  apply H. Qed.

(** **** Exercise: 3 stars, standard (nth_error_always_none) *)

(** 请仿照上面的 [specialize_example]，使用 [specialize] 来证明以下引理。
    不要使用 [induction]。 *)
Lemma nth_error_always_none: forall (l : list nat),
  (forall i, nth_error l i = None) ->
  l = [].
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 在 [apply] 之前使用 [specialize]，又为我们提供了另一种控制 [apply]
    在何处发挥作用的方式。 *)
Example trans_eq_example''' : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  specialize trans_eq with (y:=[c;d]) as H.
  apply H.
  apply eq1.
  apply eq2. Qed.
(** 注意事项：
    - 我们可以对【全局语境|Global Context】中的事实使用 [specialize]，
      而不只是局部假设。
    - 末尾的 [as...] 子句会告诉 [specialize] 在这种情况下如何命名新的假设。 *)

(* ################################################################# *)
(** * 变换归纳假设 *)

(** 在 Rocq 中做【归纳证明|Inductive Proof】时，
    控制归纳假设的确切形式有时很重要。
    特别是在调用 [induction] 之前，
    可能需要小心选择用 [intros] 将哪些假设从目标移到语境中。

    例如，假设想证明 [double] 是单射的：
    它会将不同的【实参|Argument】映射到不同的结果。

       Theorem double_injective: forall n m,
         double n = double m ->
         n = m.

    此证明的开头方式有点微妙：如果我们以

       intros n. induction n.

    开始，那么一切都会顺利。但如果我们一开始就引入两个【变量|Variable】

       intros n m. induction n.

    那么我们就会在归纳情况中途卡住... *)

Theorem double_injective_FAILED : forall n m,
  double n = double m ->
  n = m.
Proof.
  intros n m. induction n as [| n' IHn'].
  - (* n = O *) simpl. intros eq. destruct m as [| m'] eqn:E.
    + (* m = O *) reflexivity.
    + (* m = S m' *) discriminate eq.
  - (* n = S n' *) intros eq. destruct m as [| m'] eqn:E.
    + (* m = O *) discriminate eq.
    + (* m = S m' *) f_equal.

(** 此时，归纳假设 [IHn'] 【不会】给出 [n' = m']：会有个额外的 [S] 阻碍。
    因此该目标无法证明。 *)

Abort.

(** 哪里出了问题？ *)

(** 问题在于，调用归纳假设的地方已经把 [m] 引入语境中。
    直观上，我们已经告诉 Rocq「考虑具体的 [n] 和 [m]...」。
    现在必须为那些【具体的】 [n] 和 [m] 证明 [double n = double m]，
    然后才有 [n = m]。

    下一个策略 [induction n] 告诉 Rocq：对 [n] 归纳来证明该目标。
    即要证明对【所有的】 [n]，命题

      - [P n] = 「若 [double n = double m]，则 [n = m]」

    成立，需通过证明

      - [P O]

        （即，若「[double O = double m] 则 [O = m]」）和

      - [P n -> P (S n)]

        （即，若「[double n = double m] 则 [n = m]」蕴含
        「若 [double (S n) = double m] 则 [S n = m]」）来得出。

    如果仔细观察第二个语句，会发现它说了奇怪的事情：
    对于一个【具体的】 [m]，若知道

      - 「若 [double n = double m] 则 [n = m]」

    那么我们就能证明

       - 「若 [double (S n) = double m] 则 [S n = m]」。

    要理解为什么它很奇怪，我们来考虑一个具体的 [m] --
    比如说 [5]。该语句就会这样说：如果我们知道

      - [Q] = 「若 [double n = 10] 则 [n = 5]」

    那么我们就能证明

      - [R] = 「若 [double (S n) = 10] 则 [S n = 5]」。

    但是知道 [Q] 对于证明 [R] 来说并没有任何帮助！如果我们试着根据 [Q]
    证明 [R]，就会以「假设 [double (S n) = 10]...」这样的句子开始，
    不过之后我们就会卡住：知道 [double (S n)] 为 [10] 并不能告诉我们
    [double n] 是否为 [10]。（实际上，它强烈地表示 [double n] 【不是】 [10]！）
    因此 [Q] 是没有用的。 *)

(** 当 [m] 已在语境中时，试图对 [n] 做归纳来完成此证明是行不通的。
    之后要证明的是涉及【每一个】 [n] 的命题，而不只是【特定的】 [m]。 *)

(** 对 [double_injective] 的成功证明会在对 [n] 调用 [induction] 策略时，
    让 [m] 在【目标语句|Goal Statement】中保持【全称量化|Universally Quantified】： *)

Theorem double_injective : forall n m,
  double n = double m ->
  n = m.
Proof.
  intros n. induction n as [| n' IHn'].
  - (* n = O *) simpl. intros m eq. destruct m as [| m'] eqn:E.
    + (* m = O *) reflexivity.
    + (* m = S m' *) discriminate eq.
  - (* n = S n' *)

(** 注意，此时的证明目标和归纳假设是不同的。
    证明目标要求证明更一般的事情：为【每一个】 [m] 证明该语句。
    归纳假设 [IH] 相应地更加灵活，
    允许我们在应用归纳假设时选择任何想要的 [m]。 *)

    intros m eq.

(** 现在我们选择了一个具体的 [m] 并引入了假设 [double n = double m]。
    由于我们对 [n] 做了分类讨论，因此还要对 [m] 做分类讨论来保持两边「同步」。 *)

    destruct m as [| m'] eqn:E.
    + (* m = O *)

(** 0 的情况很显然： *)

    discriminate eq.
    + (* m = S m' *)
      f_equal.

(** 到这里，由于在 [destruct m] 的第二个分支中，
    语境中的 [m'] 就是我们开始讨论的 [m] 的前趋。
    我们也在归纳的 [S] 分支中，这正合适。
    若在归纳假设中用当前的 [m']（此实例由下一步的 [apply] 自动产生）
    实例化一般的 [m]，那么 [IHn'] 就刚好能给出结束此证明所需的东西。 *)

      apply IHn'. simpl in eq. injection eq as goal. apply goal. Qed.

(** 要点是：使用归纳时要小心，不要试图证明过于具体的东西。
    当对 [n] 归纳，来证明一个在 [n] 和 [m] 上量化的【性质|Property】时，
    让 [m] 保持「【通用|Generic】」有时至关重要。 *)

(** 以下练习进一步强化了 [=?] 与 [=] 之间的联系，并遵循相同的模式。 *)
(** **** Exercise: 2 stars, standard (eqb_true) *)
Theorem eqb_true : forall n m,
  n =? m = true -> n = m.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, advanced, optional (eqb_true_informal)

    给出一个详细的 [eqb_true] 非形式化证明，明确陈述归纳假设，
    量词要尽可能明确。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_informal_proof : option (nat*string) := None.
(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (plus_n_n_injective)

    除了小心使用 [intros]，还要练习
    在本证明中使用「in」的变体。（提示：使用 [plus_n_Sm]。）*)
Theorem plus_n_n_injective : forall n m,
  n + n = m + m ->
  n = m.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 在 [induction] 之前做一点 [intros]，以获得更一般的归纳假设，并非总是奏效。
    有时需要对量化的变量做一下【重排】。例如，假设想通过对 [m]
    而非 [n] 归纳来证明 [double_injective]。 *)

Theorem double_injective_take2_FAILED : forall n m,
  double n = double m ->
  n = m.
Proof.
  intros n m. induction m as [| m' IHm'].
  - (* m = O *) simpl. intros eq. destruct n as [| n'] eqn:E.
    + (* n = O *) reflexivity.
    + (* n = S n' *) discriminate eq.
  - (* m = S m' *) intros eq. destruct n as [| n'] eqn:E.
    + (* n = O *) discriminate eq.
    + (* n = S n' *) f_equal.
        (* 和前面一样，又卡在这儿了。 *)
Abort.

(** 问题在于：要对 [m] 归纳，首先必须对 [n] 归纳。
    （若不引入任何东西就执行 [induction m]，Rocq 会自动引入 [n]！） *)

(** 可以对它做什么？一种可能是改写该引理的陈述，让 [m] 在 [n] 之前量化。
    这样可行，但不够好：我们不想为适应具体证明策略而调整引理陈述。
    我们更想以最清晰自然的方式陈述它。 *)

(** 可以先引入所有量化的变量，再【重新一般化|re-generalize】其中的一个或几个：
    选择性地从语境中挑出几个变量，放回证明目标的开始处。
    用 [generalize dependent] 策略就能做到。*)

Theorem double_injective_take2 : forall n m,
  double n = double m ->
  n = m.
Proof.
  intros n m.
  (* [n] 和 [m] 都在语境中 *)
  generalize dependent n.
  (* 现在 [n] 回到了目标中，可以对 [m] 归纳并得到足够一般的归纳假设了。 *)
  induction m as [| m' IHm'].
  - (* m = O *) simpl. intros n eq. destruct n as [| n'] eqn:E.
    + (* n = O *) reflexivity.
    + (* n = S n' *) discriminate eq.
  - (* m = S m' *) intros n eq. destruct n as [| n'] eqn:E.
    + (* n = O *) discriminate eq.
    + (* n = S n' *) f_equal.
      apply IHm'. injection eq as goal. apply goal. Qed.

(** 来看此定理的非形式化证明。
    注意：保持 [n] 的量化状态、并通过归纳证明的命题，
    对应于形式化证明中依赖的一般化。

    【定理】：对于任何自然数 [n] 和 [m]，若 [double n = double m]，则 [n = m]。

    【证明】：令 [m] 为一个 [nat]。对 [m] 归纳。
    需要证明：对任何 [n]，若 [double n = double m]，则 [n = m]。

      - 首先，设 [m = 0]，而 [n] 是一个数使得 [double n = double m]。
        我们必须证明 [n = 0]。

        由于 [m = 0]，根据 [double] 的定义，我们有 [double n = 0]。此时对于 [n]
        需要考虑两种情况。若 [n = 0]，则得证，因为 [m = 0 = n]，正如所需。
        否则，若对于某个 [n'] 有 [n = S n']，我们就会导出矛盾：根据 [double]
        的定义，我们可得出 [double n = S (S (double n'))]，但它与 [double n = 0]
        相矛盾。

      - 其次，设 [m = S m']，而 [n] 同样是一个数使得 [double n = double m]。
        我们必须证明 [n = S m']，根据归纳假设，对于任何数 [s]，若
        [double s = double m']，则 [s = m']。

        根据 [m = S m'] 的事实以及 [double] 的定义我们有 [double n = S (S (double m'))]。
        此时对于 [n] 需要考虑两种情况。

        若 [n = 0]，则根据 [double n = 0] 的定义会得出矛盾。

        故存在 [n'] 使得 [n = S n']。再次根据 [double] 之定义，可得 [S (S
        (double n')) = S (S (double m'))]。再由构造子单射可知 [double n' =
        double m']。以[n'] 代入归纳假设，推得 [n' = m']，故显然 [S n' = S m']，
        因此 [S n' = n]，[S m' = m]，所以原命题得证。 [] *)

(* ################################################################# *)
(** * 用条件语句改写 *)

(** 假设想证明 [plus] 是 [minus] 的【逆|Inverse】。
    由于处理的是自然数，需要一个假设来防止 [minus] 【截断|Truncate】
    其结果。有了这个假设，归纳假设就变成了
    [forall m, n' <=? m = true -> (m - n') + n' = m]。
    证明开头使用了已见过的技术。
    特别注意：是在引入 [m] 之前对 [n] 做归纳，
    因此归纳假设会变得足够一般。 *)

Lemma sub_add_leb : forall n m, n <=? m = true -> (m - n) + n = m.
Proof.
  intros n.
  induction n as [| n' IHn'].
  - (* n = 0 *)
    intros m H. rewrite add_0_r. destruct m as [| m'].
    + (* m = 0 *)
      reflexivity.
    + (* m = S m' *)
      reflexivity.
  - (* n = S n' *)
    intros m H. destruct m as [| m'].
    + (* m = 0 *)
      discriminate.
    + (* m = S m' *)
      simpl in H. simpl. rewrite <- plus_n_Sm.

(** 此时，需要根据假设 [(n' <=? m') = true]
    证明 [S ((m' - n') + n') = S m']。可以用 [assert] 策略，
    根据归纳假设证明 [(m' - n') + n' = m']。
    也可以直接用 [rewrite]：
    若用形如 [P -> a = b] 的【条件语句|Conditional Statement】改写，
    Rocq 会尝试用 [a = b] 改写，
    然后要求我们在新的子目标中证明 [P]。
    若该语句有多个假设，则每个假设都会产生一个子目标。 *)

      rewrite IHn'.
      * reflexivity.
      * apply H.
Qed.

(** **** Exercise: 3 stars, standard, especially useful (gen_dep_practice)

    请对 [l] 归纳来证明它。 *)

Theorem nth_error_after_last: forall (n : nat) (X : Type) (l : list X),
  length l = n ->
  nth_error l n = None.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 展开定义 *)

(** 有时需要手动展开由 [Definition] 引入的名称，
    以便操作它所表示的表达式。

    例如，若定义... *)

Definition square n := n * n.

(** ...并试图证明一个关于 [square] 的简单事实... *)

Lemma square_mult : forall n m, square (n * m) = square n * square m.
Proof.
  intros n m.
  simpl.

(** ...那么会卡住：[simpl] 无法化简任何东西。
    我们尚未证明任何关于 [square] 的事实，
    也就没有任何可以用来 [apply] 或 [rewrite] 的东西。 *)

(** 为此，我们可以手动用 [unfold] 展开 [square] 的定义： *)

  unfold square.

(** 现在我们有很多工作要做：等式两边都是涉及乘法的表达式，
    而关于乘法的事实很多。特别是，我们知道它满足交换律和结合律，
    该引理据此不难证明。 *)

  rewrite mult_assoc.
  assert (H : n * m * n = n * n * m).
    { rewrite mul_comm. apply mult_assoc. }
  rewrite H. rewrite mult_assoc. reflexivity.
Qed.

(** 现在，是时候讨论下展开和化简了。

    已经观察到：像 [simpl]、[reflexivity] 和 [apply] 这样的策略，
    通常总会在需要时自动展开函数的定义。例如，若将 [foo m] 定义为常量 [5]... *)

Definition foo (x: nat) := 5.

(** ...那么在以下证明中，[simpl]（或 [reflexivity]，若忽略 [simpl]）
    会把 [foo m] 展开为 [(fun x => 5) m]，并进一步化简为 [5]。 *)

Fact silly_fact_1 : forall m, foo m + 1 = foo (m + 1) + 1.
Proof.
  intros m.
  simpl.
  reflexivity.
Qed.

(** 然而，这种自动展开有些保守。例如，若我们用模式匹配定义稍微复杂点的函数... *)

Definition bar x :=
  match x with
  | O => 5
  | S _ => 5
  end.

(** ...那么类似的证明就会被卡住： *)

Fact silly_fact_2_FAILED : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  simpl. (* 啥也没做！ *)
Abort.

(** [simpl] 没有进展的原因在于：
    它注意到展开 [bar m] 后会留下被匹配的 [m]，这是一个变量，
    因此 [match] 无法进一步化简。
    它还没聪明到发现 [match] 的两个分支完全相同。
    于是它会放弃展开 [bar m]。

    类似地，展开 [bar (m+1)] 会留下一个 [match]，被匹配者是函数应用
    （即它本身，即便展开 [+] 的定义后也无法化简），因此 [simpl] 会留下它。 *)

(** 此时有两种方法可以继续。一种是用 [destruct m] 将证明分为两种情况，
    每一种都关注于更具体的 [m]（[O] vs [S _]）。在这两种情况下，
    [bar] 中的 [match] 可以继续了，证明则很容易完成。 *)

Fact silly_fact_2 : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  destruct m eqn:E.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

(** 这种方法可行，不过依赖于我们能发现隐藏在 [bar] 中的 [match]
    阻碍了证明的进展。 *)

(** 一种更直白的方式就是明确地告诉 Rocq 去展开 [bar]。 *)

Fact silly_fact_2' : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  unfold bar.

(** 现在很清楚：我们在 [=] 两边的 [match] 上都卡住了。
    不用多想就能用 [destruct] 结束证明。 *)

  destruct m eqn:E.
  - reflexivity.
  - reflexivity.
Qed.

(* ################################################################# *)
(** * 对复合表达式使用 [destruct] *)

(** 我们已经见过许多用 [destruct] 做情况分析来处理变量值的例子。
    有时还需要根据某些【表达式】的结果来推理。也可以用
    [destruct] 来做这件事。

    下面是一些示例：*)

Definition sillyfun (n : nat) : bool :=
  if n =? 3 then false
  else if n =? 5 then false
  else false.

Theorem sillyfun_false : forall (n : nat),
  sillyfun n = false.
Proof.
  intros n. unfold sillyfun.
  destruct (n =? 3) eqn:E1.
    - (* n =? 3 = true *) reflexivity.
    - (* n =? 3 = false *) destruct (n =? 5) eqn:E2.
      + (* n =? 5 = true *) reflexivity.
      + (* n =? 5 = false *) reflexivity.  Qed.

(** 在前面的证明中展开 [sillyfun] 后，会卡在
    [if (n =? 3) then ... else ...] 上。
    但 [n] 要么等于 [3] 要么不等于，
    因此可以用 [destruct (eqb n 3)] 对这两种情况推理。

    通常，[destruct] 策略可用于对任何计算结果做情况分析。
    若 [e] 的类型是归纳定义的类型 [T]，
    则对 [T] 的每个构造子 [c]，[destruct e] 都会生成一个子目标。
    目标和语境中所有的 [e] 都会被替换成 [c]。*)

(** **** Exercise: 3 stars, standard (combine_split)

    以下是 [Poly] 一章中出现过的 [split] 函数的实现： *)

Fixpoint split {X Y : Type} (l : list (X*Y))
               : (list X) * (list Y) :=
  match l with
  | [] => ([], [])
  | (x, y) :: t =>
      match split t with
      | (lx, ly) => (x :: lx, y :: ly)
      end
  end.

(** 请证明 [split] 和 [combine] 在以下情景中互为反函数： *)

Theorem combine_split : forall X Y (l : list (X * Y)) l1 l2,
  split l = (l1, l2) ->
  combine l1 l2 = l.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** [destruct] 策略的 [eqn:] 部分是可选的。
    目前大部分时间都会包含它，只为文档目的；通常可以无痛省略。

    但在用 [destruct] 解构复合表达式时，它【无法】被省略。
    [eqn:] 记录的信息十分关键：
    若丢弃它，[destruct] 会擦除完成证明时所需的信息。

    例如，假设函数 [sillyfun1] 定义如下： *)

Definition sillyfun1 (n : nat) : bool :=
  if n =? 3 then true
  else if n =? 5 then true
  else false.

(** 现在，假设想让 Rocq 相信：只有当 [n] 为奇数时，
    [sillyfun1 n] 才会产生 [true]。若像这样开始证明
    （在 [destruct] 上没有 [eqn:]）... *)

Theorem sillyfun1_odd_FAILED : forall (n : nat),
  sillyfun1 n = true ->
  odd n = true.
Proof.
  intros n eq. unfold sillyfun1 in eq.
  destruct (n =? 3).
  (* 卡住了... *)
Abort.

(** ...那么会卡住，因为语境中没有足够信息来证明目标！
    问题在于，[destruct] 执行的【替换|Substitution】相当粗暴。
    此例中，它会丢弃 [n =? 3] 的每一次【出现|Occurrence】。
    但我们需要保留关于此表达式及其如何被解构的记忆。
    因为必须能够推理：既然在情况分析的这个分支中假设了 [n =? 3 = true]，
    那么必然有 [n = 3]，由此可推出 [n] 是奇数。

    我们想要的是替换掉 [n =? 3] 所有已有的出现，
    同时向语境中添加一个等式来记录我们处在哪种情况中。
    这正是 [eqn:]【限定符|Qualifier】所做的事。 *)

Theorem sillyfun1_odd : forall (n : nat),
  sillyfun1 n = true ->
  odd n = true.
Proof.
  intros n eq. unfold sillyfun1 in eq.
  destruct (n =? 3) eqn:Heqe3.
  (* 现在我们的状态和前面卡住的地方一样了，除了语境中包含了额外的相等关系假设，
     它就是我们继续推进所需要的。 *)
    - (* e3 = true *) apply eqb_true in Heqe3.
      rewrite -> Heqe3. reflexivity.
    - (* e3 = false *)
     (* 当我们到达正在推理的函数体中第二个相等关系测试时，我们可以再次使用
        [eqn:]，以便结束此证明。 *)
      destruct (n =? 5) eqn:Heqe5.
        + (* e5 = true *)
          apply eqb_true in Heqe5.
          rewrite -> Heqe5. reflexivity.
        + (* e5 = false *) discriminate eq.  Qed.

(** **** Exercise: 2 stars, standard (destruct_eqn_practice) *)
Theorem bool_fn_applied_thrice :
  forall (f : bool -> bool) (b : bool),
  f (f (f b)) = f b.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 复习 *)

(** 现在已经见过 Rocq 中最基础的策略了。未来章节还会介绍更多，
    之后会看到更加强大的【自动化】策略，让 Rocq 帮我们处理底层细节。
    不过基本上我们已经有了完成工作所需的东西。

    下面是我们已经见过的：

      - [intros]: move hypotheses/variables from goal to context

      - [reflexivity]: finish the proof (when the goal looks like [e =
        e])

      - [apply]: prove goal using a hypothesis, lemma, or constructor

      - [apply... in H]: apply a hypothesis, lemma, or constructor to
        a hypothesis in the context (forward reasoning)

      - [apply... with...]: explicitly specify values for variables
        that cannot be determined by pattern matching

      - [specialize (H ...)]: refine a hypothesis by fixing some of
        its variables

      - [simpl]: simplify computations in the goal

      - [simpl in H]: ... or a hypothesis

      - [rewrite]: use an equality hypothesis (or lemma) to rewrite
        the goal

      - [rewrite ... in H]: ... or a hypothesis

      - [symmetry]: changes a goal of the form [t=u] into [u=t]

      - [symmetry in H]: changes a hypothesis of the form [t=u] into
        [u=t]

      - [transitivity y]: prove a goal [x=z] by proving two new subgoals,
        [x=y] and [y=z]

      - [unfold]: replace a defined constant by its right-hand side in
        the goal

      - [unfold... in H]: ... or a hypothesis

      - [destruct... as...]: case analysis on values of inductively
        defined types

      - [destruct... eqn:...]: specify the name of an equation to be
        added to the context, recording the result of the case
        analysis

      - [induction... as...]: induction on values of inductively
        defined types

      - [injection... as...]: reason by injectivity on equalities
        between values of inductively defined types

      - [discriminate]: reason by disjointness of constructors on
        equalities between values of inductively defined types

      - [replace x with y]: replaces [x] with [y] everywhere for the
        current goal, creating a subgoal that [x = y].

      - [assert (H: e)] (or [assert (e) as H]): introduce a "local
        lemma" [e] and call it [H]

      - [generalize dependent x]: move the variable [x] (and anything
        else that depends on it) from the context back to an explicit
        hypothesis in the goal formula

      - [f_equal]: change a goal of the form [f x = f y] into [x = y] *)

(* ################################################################# *)
(** * 附加练习 *)

(** **** Exercise: 3 stars, standard (eqb_sym) *)
Theorem eqb_sym : forall (n m : nat),
  (n =? m) = (m =? n).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced, optional (eqb_sym_informal)

    根据前面你对该引理的形式化证明，给出对应的非形式化证明：

   定理：对于任何自然数 [n] [m]，[n =? m = m =? n].

   证明： *)
   (* FILL IN HERE

    [] *)

(** **** Exercise: 3 stars, standard, optional (eqb_trans) *)
Theorem eqb_trans : forall n m p,
  n =? m = true ->
  m =? p = true ->
  n =? p = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced (split_combine)

    我们在前面的练习中证明了 [combine] 是 [split] 的逆。
    请用一个说明 [split] 是 [combine] 的逆的性质，完成下面的
    [split_combine_statement] 定义，然后证明该性质成立。

    提示：看一看 [Poly] 中 [combine] 的定义。
    你的性质需要考虑 [combine] 在【基本情况|Base Case】中的行为，
    它可能会丢弃一些【列表元素|List Element】。 *)

Definition split_combine_statement : Prop
  (* （“[: Prop]” 表示我们在这里命名了一个逻辑命题。） *)
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem split_combine : split_combine_statement.
Proof.
(* FILL IN HERE *) Admitted.

(* Do not modify the following line: *)
Definition manual_grade_for_split_combine : option (nat*string) := None.
(** [] *)

(** **** Exercise: 3 stars, advanced (filter_exercise) *)
Theorem filter_exercise : forall (X : Type) (test : X -> bool)
                                 (x : X) (l lf : list X),
  filter test l = x :: lf ->
  test x = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 4 stars, advanced, especially useful (forall_exists_challenge)

    定义两个递归的 [Fixpoints]：[forallb] 和 [existsb]。
    第一个检查列表中每个元素是否均满足给定的断言：

      forallb odd [1;3;5;7;9] = true
      forallb negb [false;false] = true
      forallb even [0;2;4;5] = false
      forallb (eqb 5) [] = true

    第二个检查列表中是否存在一个元素满足给定的断言：

      existsb (eqb 5) [0;2;3;6] = false
      existsb (andb true) [true;true;false] = true
      existsb odd [1;0;0;0;0;3] = true
      existsb even [] = false

    接着，用 [forallb] 和 [negb] 定义 [existsb] 的非递归版本，名为 [existsb']。

    最后，证明定理 [existsb_existsb']，它指出 [existsb'] 和 [existsb] 行为相同。 *)

Fixpoint forallb {X : Type} (test : X -> bool) (l : list X) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example test_forallb_1 : forallb odd [1;3;5;7;9] = true.
Proof. (* FILL IN HERE *) Admitted.

Example test_forallb_2 : forallb negb [false;false] = true.
Proof. (* FILL IN HERE *) Admitted.

Example test_forallb_3 : forallb even [0;2;4;5] = false.
Proof. (* FILL IN HERE *) Admitted.

Example test_forallb_4 : forallb (eqb 5) [] = true.
Proof. (* FILL IN HERE *) Admitted.

Fixpoint existsb {X : Type} (test : X -> bool) (l : list X) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example test_existsb_1 : existsb (eqb 5) [0;2;3;6] = false.
Proof. (* FILL IN HERE *) Admitted.

Example test_existsb_2 : existsb (andb true) [true;true;false] = true.
Proof. (* FILL IN HERE *) Admitted.

Example test_existsb_3 : existsb odd [1;0;0;0;0;3] = true.
Proof. (* FILL IN HERE *) Admitted.

Example test_existsb_4 : existsb even [] = false.
Proof. (* FILL IN HERE *) Admitted.

Definition existsb' {X : Type} (test : X -> bool) (l : list X) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem existsb_existsb' : forall (X : Type) (test : X -> bool) (l : list X),
  existsb test l = existsb' test l.
Proof. (* FILL IN HERE *) Admitted.

(** [] *)

(* 2026-11-26 15:06 *)
