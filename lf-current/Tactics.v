(** * Tactics: 更多基本策略 *)

(** 本章再介绍若干证明思路和策略，
    它们能让我们开始证明函数式程序更多有趣的性质。

    我们会看到：
    - 如何在【正向证明|Forward Proof】与【逆向证明|Backward Proof】
      两种风格中使用辅助引理；
    - 如何对数据构造子进行推理，特别是利用它们单射且不相交的事实；
    - 如何增强归纳假设，以及何时需要这种增强；
    - 以及按分类讨论进行推理的更多细节。 *)

Set Warnings "-notation-overridden".
From LF Require Export Poly.

(* ################################################################# *)
(** * [apply] 策略 *)

(** 我们常会遇到待证目标与语境中的某个假设或先前证明过的某条引理
    【完全一样】的情况。 *)

Theorem silly1 : forall (n m : nat),
  n = m ->
  n = m.
Proof.
  intros n m eq.

(** 我们可以像以前那样用「[rewrite -> eq.  reflexivity.]」来完成。
    也可以改用 [apply]，一步完成此证明： *)

  apply eq.  Qed.

(** [apply] 策略也可以配合【条件|Conditional】假设和引理使用。
    若被应用的语句是蕴含式，其前提会成为需要证明的新子目标。

    [apply] 也可配合【条件假设|Conditional Hypotheses】使用： *)

Theorem silly2 : forall (n m o p : nat),
  n = m ->
  (n = m -> [n;o] = [m;p]) ->
  [n;o] = [m;p].
Proof.
  intros n m o p eq1 eq2.
  apply eq2. apply eq1.  Qed.

(** 通常，[apply H] 中的 [H] 会以 [forall] 开头，
    引入一些【全称量化变量|Universally Quantified Variables】。

    Rocq 将当前目标与 [H] 的结论匹配时，会尝试为这些变量找到合适的值。
    例如，在以下证明中执行 [apply eq2] 时，[eq2] 中的全称量化变量 [q]
    会用 [n] 实例化，而 [r] 会用 [m] 实例化。 *)

Theorem silly2a : forall (n m : nat),
  (n,n) = (m,m)  ->
  (forall (q r : nat), (q,q) = (r,r) -> [q] = [r]) ->
  [n] = [m].
Proof.
  intros n m eq1 eq2.
  apply eq2. apply eq1.  Qed.

(** **** 练习： 2 stars，标准，可选 (silly_ex)

    请只用 [intros] 和 [apply] 完成以下证明。 *)
Theorem silly_ex : forall p,
  (forall n, even n = true -> even (S n) = false) ->
  (forall n, even n = false -> odd n = true) ->
  even p = true ->
  odd (S p) = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 要让 [apply] 生效，所应用事实的结论必须与目标精确匹配
    （或许在化简之后）。例如，若等式的左右两边互换，[apply] 就无法奏效。 *)

Theorem silly3 : forall (n m : nat),
  n = m ->
  m = n.
Proof.
  intros n m H.

  (** 在这里，我们无法直接使用 [apply]…… *)

  Fail apply H.

  (** ……不过可以用 [symmetry] 策略，它会交换目标中等式的左右两边。 *)

  symmetry. apply H.  Qed.

(** **** 练习： 2 stars，标准 (apply_exercise1)

    你可以对之前定义过的定理使用 [apply]，而非只对语境中的假设使用。
    用 [Search] 找出 [Lists] 中先前定义过的关于 [rev] 的定理，
    并将它用作本练习（相对较短）的解答的一部分。你不需要 [induction]。 *)

Theorem rev_exercise1 : forall (l l' : list nat),
  l = rev l' ->
  l' = rev l.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准，可选 (apply_rewrite)

    简述 [apply] 与 [rewrite] 策略的区别。哪些情况下二者都能派上用场？ *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * [apply with] 策略 *)

(** 下面这个小例子连续使用两次改写，把 [[a;b]] 变成 [[e;f]]。 *)

Example trans_eq_example : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  rewrite -> eq1. apply eq2. Qed.

(** 这种模式很常见，因此我们希望把它提取为一条引理，
    一劳永逸地记录等式具有传递性这一事实。 *)

Theorem trans_eq : forall (X:Type) (x y z : X),
  x = y -> y = z -> x = z.
Proof.
  intros X x y z eq1 eq2. rewrite -> eq1. rewrite -> eq2.
  reflexivity.  Qed.

(** 现在应该可以用 [trans_eq] 来证明上面的示例了。
    但为此需要对 [apply] 策略稍作改进。 *)

Example trans_eq_example' : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.

(** 若此时只对 Rocq 说 [apply trans_eq]，它会根据目标与引理结论的匹配，
    判断出 [X] 应实例化为 [[nat]]、[x] 应实例化为 [[a,b]]、
    [z] 应实例化为 [[e,f]]。但匹配过程并未确定 [y] 的实例：
    必须在 [apply] 调用后面加上「[with (y:=[c;d])]」来显式提供 [y] 的实例。 *)

  apply trans_eq with (y:=[c;d]).
  apply eq1. apply eq2.   Qed.

(** 其实，在 [with] 这个【子句|Clause】中，[y] 并非必需。
    Rocq 通常足够聪明，能判断出我们正在【实例化|Instantiation】哪个变量，
    因此也可以直接写成 [apply trans_eq with [c;d]]。 *)

(** Rocq 还提供了一个【内置策略|Built-In Tactic】[transitivity]，
    作用与使用 [trans_eq] 相同。和 [apply with] 一样，
    该策略也要求我们说明想要的实例。 *)

Example trans_eq_example'' : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  transitivity [c;d].
  apply eq1. apply eq2.   Qed.

(** **** 练习： 3 stars，标准，可选 (trans_eq_exercise) *)
Example trans_eq_exercise : forall (n m o p : nat),
     m = (minustwo o) ->
     (n + p) = m ->
     (n + p) = (minustwo o).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * [injection] 与 [discriminate] 策略 *)

(** 回想自然数的定义：

     Inductive nat : Type :=
       | O
       | S (n : nat).

    从定义可以明显看出，每个数都具有两种形式之一：
    要么是构造子 [O]，要么是把构造子 [S] 应用到另一个数上。
    但其中还隐含了两个不那么显眼的事实：

    - 构造子 [S] 是【单射|Injective】（或【一对一|One-to-One】）的。
      即若 [S n = S m]，则必有 [n = m]。

    - 构造子 [O] 和 [S] 是【不相交|Disjoint】的。
      即对任意 [n]，[O] 都不等于 [S n]。 *)

(** 类似的原理也适用于所有归纳定义的类型：
    所有构造子都是单射的，由不同构造子构造出的值绝不会相等。
    对于列表，[cons] 构造子是单射的，[nil] 则不同于任何非空列表。
    对于布尔值，[true] 和 [false] 是不同的。
    （既然 [true] 和 [false] 都不接受参数，其单射性也就无从谈起。）
    其它归纳类型也同理。 *)

(** 我们可以用在 [Basics.v] 中定义的 [pred] 函数来【证明】[S] 的单射性。 *)

Theorem S_injective : forall (n m : nat),
  S n = S m ->
  n = m.
Proof.
  intros n m H1.
  assert (H2: n = pred (S n)). { reflexivity. }
  rewrite H2. rewrite H1. simpl. reflexivity.
Qed.

(** 上面用到的 [assert] 策略会把给定的【假设|Hypothesis】
    添加到【语境|Context】中，
    但会先要求你把它作为新的【目标|Goal】证明出来。

    这种证明【单射性|Injectivity】的技巧可推广到任意构造子：
    只要写出与 [pred] 等价的函数，也就是能「撤销」一次构造子应用的函数。

    作为更方便的替代，Rocq 提供了 [injection] 策略，
    让我们能利用任意构造子的单射性。下面是使用 [injection]
    对上述定理给出的另一种证明： *)

Theorem S_injective' : forall (n m : nat),
  S n = S m ->
  n = m.
Proof.
  intros n m H.

(** 在此写上 [injection H as Hnm]，可让 Rocq
    利用构造子的单射性，产生所有能从 [H] 推出的等式（本例中为 [n = m]）。
    每个这样的等式都会作为假设（本例中名为 [Hnm]）加入语境。 *)

  injection H as Hnm. apply Hnm.
Qed.

(** 下面是个更有趣的示例，展示 [injection] 如何一次得出多个等式。 *)

Theorem injection_ex1 : forall (n m o : nat),
  [n;m] = [o;o] ->
  n = m.
Proof.
  intros n m o H.
  (* 已在课上完成 *)
  injection H as H1 H2.
  rewrite H1. rewrite H2. reflexivity.
Qed.

(** **** 练习： 3 stars，标准 (injection_ex3) *)
Example injection_ex3 : forall (X : Type) (x y z : X) (l j : list X),
  x :: y :: l = z :: j ->
  j = z :: l ->
  x = y.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 构造子的单射性就讲到这里。那么不相交性呢？ *)

(** 【不相交性原理|Principle Of Disjointness】表明，
    以不同构造子开头的两个【项|Term】（如 [O] 与 [S]，或 [true] 与 [false]）
    永远不可能相等。因此，只要我们在某个语境中【假定|Assume】了
    两个这样的项相等，就有理由得出任何想要的结论，因为这个假设本身荒谬绝伦。 *)

(** [discriminate] 策略体现了这一原理：
    它用于处理涉及不同构造子间等式的假设（例如 [false = true]），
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

(** 这些示例都是【爆炸原理|Principle Of Explosion】的实例，
    这一逻辑原理断言：【矛盾假设|Contradictory Hypothesis】能推出任何东西
    （即便是明显为假的东西！）。 *)

(** 若觉得爆炸原理令人困惑，请记住：
    这些证明【并不是】在表明该语句的结论成立，
    而是在表明：若【前提|Premise】所描述的荒谬情形真的以某种方式成立，
    则荒谬的结论也会成立；因为那时我们将生活在一个
    每个语句都为真的不一致宇宙中。

    下一章会更详细地探讨爆炸原理。 *)

(** **** 练习： 1 star，标准 (discriminate_ex3) *)
Example discriminate_ex3 :
  forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = [] ->
    x = z.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 再看一个更有用的例子：用 [discriminate]
    在自然数的两种相等概念（[=] 与 [=?]）之间建立联系。 *)
Theorem eqb_0_l : forall n,
   0 =? n = true -> n = 0.
Proof.
  intros n.

(** 我们可以对 [n] 做分类讨论。第一种情况是平凡的。 *)

  destruct n as [| n'] eqn:E.
  - (* n = 0 *)
    intros H. reflexivity.

(** 然而第二种情况看起来并不简单：假定 [0 =? (S n') = true]，
    却要证明 [S n' = 0]！出路在于观察到这个假设本身荒谬： *)

  - (* n = S n' *)
    simpl.

(** 对这个假设使用 [discriminate]，
    Rocq 会确认当前子目标不可能成立，并将其移除，不再考虑。 *)

    intros H. discriminate H.
Qed.

(** 构造子的单射性让我们能论证 [forall (n m : nat), S n = S m -> n = m]。
    该蕴含式的逆命题是有关构造子与函数的一个更普遍事实的实例，
    下面会用到它： *)

Theorem f_equal : forall (A B : Type) (f: A -> B) (x y: A),
  x = y -> f x = f y.
Proof. intros A B f x y eq. rewrite eq.  reflexivity.  Qed.

Theorem eq_implies_succ_equal : forall (n m : nat),
  n = m -> S n = S m.
Proof. intros n m H. apply f_equal. apply H. Qed.

(** 还有一个名为 [f_equal] 的策略能直接证明这类定理。
    给定形如 [f a1 ... an = g b1 ... bn] 的目标，[f_equal] 会产生
    形如 [f = g]、[a1 = b1]、……、[an = bn] 的【子目标|Subgoal】；
    其中足够简单的子目标（例如可由 [reflexivity] 立即证明的）会被自动消除。 *)

Theorem eq_implies_succ_equal' : forall (n m : nat),
  n = m -> S n = S m.
Proof. intros n m H. f_equal. apply H. Qed.

(* ################################################################# *)
(** * 对假设使用策略 *)

(** 默认情况下，多数策略作用于目标公式，而语境保持不变。
    不过多数策略也有变体，可对语境中的语句执行类似操作。

    例如，[simpl in H] 会对语境中的假设 [H] 化简。 *)

Theorem S_inj : forall (n m : nat) (b : bool),
  ((S n) =? (S m)) = b  ->
  (n =? m) = b.
Proof.
  intros n m b H. simpl in H. apply H.  Qed.

(** 类似地，[apply L in H] 会把语境中的某个条件语句 [L]
    （比如形如 [X -> Y]）与假设 [H] 匹配。
    与普通的 [apply] 不同（后者把匹配 [Y] 的目标改写为子目标 [X]），
    [apply L in H] 会用 [X] 匹配 [H]；若匹配成功，就把 [H] 替换为 [Y]。

    换言之，[apply L in H] 给出了一种「正向推理」：
    已知 [X -> Y] 和一个匹配 [X] 的假设，就能得到一个匹配 [Y] 的假设。

    相比之下，[apply L] 是「反向推理」：它表示若已知 [X -> Y]
    且要证明 [Y]，则只需证明 [X]。

    下面是前面证明的一种变体，它始终使用正向推理而非反向推理。 *)

Theorem silly4 : forall (n m p q : nat),
  (n = m -> p = q) ->
  m = n ->
  q = p.
Proof.
  intros n m p q EQ H.
  symmetry in H. apply EQ in H. symmetry in H.
  apply H.  Qed.

(** 正向推理从【给定】的东西出发（前提、已证明的定理），
    从中迭代地推出结论，直到抵达目标。
    反向推理则从【目标】出发，逐层推理哪些前提能蕴含目标，
    直到抵达前提或已证明的定理。

    数学或计算机科学课堂上的非形式化证明往往使用正向推理。
    相比之下，Rocq 的惯用风格通常偏爱反向推理，
    不过在有些情况下，正向推理更容易思考。 *)

(* ################################################################# *)
(** * 特殊化假设 *)

(** 另一个方便处理假设的策略是 [specialize]。
    它本质上只是 [assert] 和 [apply] 的组合，
    不过通常能提供一种相当顺畅的方式，把过于一般的假设落实到具体情形。
    工作方式如下：

    若 [H] 是当前语境中的【量化假设|Quantified Hypothesis】，
    即 [H : forall (x:T), P]，则 [specialize H with (x := e)]
    会把 [H] 修改成将 [P] 中的 [x] 替换为 [e] 后的样子。

    例如： *)

Theorem specialize_example: forall n,
     (forall m, m*n = 0)
  -> n = 0.
Proof.
  intros n H.
  specialize H with (m := 1).
  rewrite mult_1_l in H.
  apply H. Qed.

(** **** 练习： 3 stars，标准 (nth_error_always_none) *)

(** 请仿照上面的 [specialize_example]，使用 [specialize] 来证明以下引理。
    不要使用 [induction]。 *)
Lemma nth_error_always_none: forall (l : list nat),
  (forall i, nth_error l i = None) ->
  l = [].
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 在 [apply] 之前使用 [specialize]，又给了我们一种控制 [apply]
    作用位置的方法。 *)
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
    - 末尾的 [as...] 子句用来告诉 [specialize] 本例中新假设该叫什么名字。 *)

(* ################################################################# *)
(** * 变换归纳假设 *)

(** 在 Rocq 中做【归纳证明|Inductive Proof】时，
    控制归纳假设的确切形式有时至关重要。
    特别是在调用 [induction] 之前，可能需要小心选择
    用 [intros] 把哪些假设从目标移到语境中。

    例如，假设要证明 [double] 是单射的，
    即它把不同的【实参|Argument】映射到不同的结果：

       Theorem double_injective: forall n m,
         double n = double m ->
         n = m.

    这个证明的开头有点微妙：若以

       intros n. induction n.

    开头，一切都会顺利。但若一开始就引入两个【变量|Variable】

       intros n m. induction n.

    就会在归纳情形中途卡住…… *)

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

(** 此时归纳假设 [IHn'] 【不会】给出 [n' = m']：中间多了一个 [S]，
    因此目标无法证明。 *)

Abort.

(** 哪里出了问题？ *)

(** 问题在于，调用归纳假设时，[m] 已经被引入语境。
    直观地说，我们已经告诉 Rocq「考虑某个特定的 [n] 和 [m]……」，
    于是现在要证明的是：若对【这些特定的】 [n] 和 [m]
    有 [double n = double m]，则 [n = m]。

    接下来的策略 [induction n] 对 Rocq 说：我们将对 [n] 归纳来证明目标。
    也就是说，我们要通过证明以下两件事，来证明对【所有】 [n]，命题

      - [P n] = 「若 [double n = double m]，则 [n = m]」

    成立：

      - [P O]

        （即「若 [double O = double m]，则 [O = m]」），以及

      - [P n -> P (S n)]

        （即由「若 [double n = double m]，则 [n = m]」可推出
        「若 [double (S n) = double m]，则 [S n = m]」）。

    仔细看第二个语句，它说的其实很奇怪：对于某个【特定的】 [m]，
    若已知

      - 「若 [double n = double m]，则 [n = m]」

    则能证明

       - 「若 [double (S n) = double m]，则 [S n = m]」。

    要明白它怪在哪里，不妨设想一个具体的 [m]，比如 [5]。
    该语句就成了：若已知

      - [Q] = 「若 [double n = 10]，则 [n = 5]」

    则能证明

       - [R] = 「若 [double (S n) = 10]，则 [S n = 5]」。

    然而，知道 [Q] 对证明 [R] 毫无帮助！若尝试由 [Q] 证明 [R]，
    我们会以「假设 [double (S n) = 10]……」开头，但随后就卡住了：
    知道 [double (S n)] 等于 [10]，对判断 [double n] 是否为 [10] 毫无帮助
    （实际上，它强烈表明 [double n] 【不是】 [10]！）。
    因此 [Q] 毫无用处。 *)

(** 当 [m] 已在语境中时，对 [n] 归纳来证此定理行不通：
    此时要证的语句涉及【每一个】 [n]，却只涉及一个【特定的】 [m]。 *)

(** 对 [double_injective] 的成功证明，会在对 [n] 调用 [induction] 时，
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

(** 注意，这次目标和归纳假设都不同了：
    目标要求证明更一般的事情（即必须对【每一个】 [m] 证明该语句），
    而归纳假设 [IH'] 也相应地更灵活，
    允许我们在应用它时选择任意 [m]。 *)

    intros m eq.

(** 现在我们选定了某个 [m]，并引入了假设 [double n = double m]。
    由于正在对 [n] 做分类讨论，还需要对 [m] 做分类讨论，以保持两者同步。 *)

    destruct m as [| m'] eqn:E.
    + (* m = O *)

(** 0 的情形很显然： *)

    discriminate eq.
    + (* m = S m' *)
      f_equal.

(** 现在我们在 [destruct m] 的第二个分支中，
    语境里的 [m'] 正是最初讨论的 [m] 的前驱；
    同时我们又处在归纳的 [S] 分支，这正合适。
    若把归纳假设中一般的 [m] 实例化为当前的 [m']
    （下一步的 [apply] 会自动完成这一实例化），
    [IHn'] 就恰好给出完成证明所需的东西。 *)

      apply IHn'. simpl in eq. injection eq as goal. apply goal. Qed.

(** 要点是：使用归纳时要小心，别去证明过于具体的东西。
    当对 [n] 归纳来证明一个在 [n] 和 [m] 上量化的【性质|Property】时，
    让 [m] 保持【通用|Generic】有时至关重要。 *)

(** 下面的练习进一步强化 [=?] 与 [=] 之间的联系，并沿用同样的模式。 *)
(** **** 练习： 2 stars，标准 (eqb_true) *)
Theorem eqb_true : forall n m,
  n =? m = true -> n = m.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，高级，可选 (eqb_true_informal)

    给出 [eqb_true] 的一个细致的非形式化证明：
    明确写出归纳假设，并在所有地方尽量明确量词。 *)

(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_informal_proof : option (nat*string) := None.
(** [] *)

(** **** 练习： 3 stars，标准，特别有用 (plus_n_n_injective)

    除了注意 [intros] 的用法，还要在证明中练习使用「in」变体。
    （提示：使用 [plus_n_Sm]。） *)
Theorem plus_n_n_injective : forall n m,
  n + n = m + m ->
  n = m.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 在 [induction] 之前少做几次 [intros] 以获得更一般的归纳假设，
    这并非总能奏效；有时需要对量化变量进行【重排】。例如，
    假设想通过对 [m] 而非 [n] 归纳来证明 [double_injective]。 *)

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

(** 问题在于：要对 [m] 归纳，必须先引入 [n]。
    （若不先引入任何东西就直接执行 [induction m]，Rocq 会自动引入 [n]！） *)

(** 那该怎么办呢？一种可能是改写引理的陈述，让 [m] 在 [n] 之前量化。
    这样虽然可行，但并不理想：我们不想为了迎合某种证明策略而扭曲引理的陈述，
    而想以最清晰、最自然的方式陈述它们。 *)

(** 可以先引入所有量化的变量，再【重新一般化|Re-Generalize】其中
    一个或几个：选择性地从语境中挑出几个变量，放回目标的前端。
    用 [generalize dependent] 策略就能做到。 *)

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

(** 来看此定理的非形式化证明。注意，我们通过归纳所证明的命题
    让 [n] 保持量化，这对应于形式化证明中 [generalize dependent] 的使用。

    【定理】：对任意自然数 [n] 和 [m]，若 [double n = double m]，则 [n = m]。

    【证明】：任取一个 [nat] [m]。我们对 [m] 归纳，证明：
    对任意 [n]，若 [double n = double m]，则 [n = m]。

      - 首先，设 [m = 0]，并设 [n] 是满足 [double n = double m] 的任意数。
        必须证明 [n = 0]。

        由于 [m = 0]，根据 [double] 的定义，有 [double n = 0]。
        对 [n] 分两种情况讨论。若 [n = 0]，则得证，
        因为 [m = 0 = n]，正如所需。否则可设 [n = S n']（对某个 [n']），
        于是导出矛盾：根据 [double] 的定义，可得
        [double n = S (S (double n'))]，但这与 [double n = 0] 相矛盾。

      - 其次，设 [m = S m']，并设 [n] 仍满足 [double n = double m]。
        必须证明 [n = S m']，此时归纳假设为：对任意数 [s]，
        若 [double s = double m']，则 [s = m']。

        由 [m = S m'] 以及 [double] 的定义，有
        [double n = S (S (double m'))]。对 [n] 分两种情况讨论。

        若 [n = 0]，则由定义有 [double n = 0]，矛盾。

        于是可设 [n = S n']（对某个 [n']）。再次由 [double] 的定义，
        有 [S (S (double n')) = S (S (double m'))]，由构造子的单射性
        可得 [double n' = double m']。把 [n'] 代入归纳假设，
        即得 [n' = m']，从而立即有 [S n' = S m']。
        由于 [S n' = n] 且 [S m' = m]，这正是所要证明的。 [] *)

(* ################################################################# *)
(** * 用条件语句改写 *)

(** 假设想证明 [plus] 是 [minus] 的【逆|Inverse】。
    由于处理的是自然数，需要一个假设来防止 [minus] 【截断|Truncate】结果。
    有了这个假设，归纳假设就变成了
    [forall m, n' <=? m = true -> (m - n') + n' = m]。
    证明的开头用到了我们已经见过的技巧。特别注意：
    这里是在引入 [m] 之前对 [n] 做归纳，因此归纳假设才足够一般。 *)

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

(** 此时，需要根据假设 [(n' <=? m') = true]，
    证明 [S ((m' - n') + n') = S m']。可以用 [assert] 策略，
    由归纳假设证明 [(m' - n') + n' = m']。
    不过也可以直接用 [rewrite]：若用形如 [P -> a = b] 的
    【条件语句|Conditional Statement】改写，Rocq 会尝试用 [a = b] 改写，
    然后要求我们在新的子目标中证明 [P]。
    若该语句有多个假设，则每个假设都会产生一个子目标。 *)

      rewrite IHn'.
      * reflexivity.
      * apply H.
Qed.

(** **** 练习： 3 stars，标准，特别有用 (gen_dep_practice)

    请通过对 [l] 归纳来证明它。 *)

Theorem nth_error_after_last: forall (n : nat) (X : Type) (l : list X),
  length l = n ->
  nth_error l n = None.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 展开定义 *)

(** 有时需要手动展开由 [Definition] 引入的名称，
    以便操作它所表示的表达式。

    例如，若定义…… *)

Definition square n := n * n.

(** ……并试图证明一个关于 [square] 的简单事实…… *)

Lemma square_mult : forall n m, square (n * m) = square n * square m.
Proof.
  intros n m.
  simpl.

(** ……那么似乎就卡住了：[simpl] 化简不了任何东西，
    而且由于还没有证明任何关于 [square] 的事实，
    也没有可供 [apply] 或 [rewrite] 使用的东西。 *)

(** 为此，我们可以手动用 [unfold] 展开 [square] 的定义： *)

  unfold square.

(** 现在手头有很多可用的材料：等式两边都是涉及乘法的表达式，
    而我们掌握大量关于乘法的事实。特别是知道乘法满足交换律和结合律，
    由此不难完成证明。 *)

  rewrite mult_assoc.
  assert (H : n * m * n = n * n * m).
    { rewrite mul_comm. apply mult_assoc. }
  rewrite H. rewrite mult_assoc. reflexivity.
Qed.

(** 现在该进一步讨论展开与化简了。

    我们已经看到，[simpl]、[reflexivity] 和 [apply] 这类策略
    在能推进证明时，往往会自动展开函数定义。例如，若把 [foo m]
    定义为常量 [5]…… *)

Definition foo (x: nat) := 5.

(** ……则下面证明中的 [simpl]（或者省略 [simpl] 时的 [reflexivity]）
    会把 [foo m] 展开为 [(fun x => 5) m]，并进一步化简为 [5]。 *)

Fact silly_fact_1 : forall m, foo m + 1 = foo (m + 1) + 1.
Proof.
  intros m.
  simpl.
  reflexivity.
Qed.

(** 然而，这种自动展开有些保守。例如，若定义一个稍复杂、
    带模式匹配的函数…… *)

Definition bar x :=
  match x with
  | O => 5
  | S _ => 5
  end.

(** ……则类似的证明就会卡住： *)

Fact silly_fact_2_FAILED : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  simpl. (* 什么也没做！ *)
Abort.

(** [simpl] 在这里没有进展，是因为它发现：试探性地展开
    [bar m] 后，剩下一个 [match]，其被匹配项 [m] 是变量，
    因此无法进一步化简；它又不够聪明，看不出 [match] 的两个分支
    完全相同，于是放弃展开 [bar m]，原样保留。

    类似地，试探性展开 [bar (m+1)] 会留下一个 [match]，
    其被匹配项是函数应用（即使展开 [+] 的定义也无法化简），
    所以 [simpl] 同样原样保留。 *)

(** 此时有两种办法继续。一是用 [destruct m] 把证明分成两种情况，
    分别对应更具体的 [m]（[O] 或 [S _]）。两种情况下 [bar] 里的
    [match] 都能继续化简，证明也就容易完成。 *)

Fact silly_fact_2 : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  destruct m eqn:E.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

(** 这种办法可行，但前提是我们能看出：
    阻碍进展的是隐藏在 [bar] 中的 [match]。 *)

(** 更直白的办法是明确告诉 Rocq 展开 [bar]。 *)

Fact silly_fact_2' : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  unfold bar.

(** 现在可以看清，我们卡在 [=] 两边的 [match] 表达式上；
    此时用 [destruct] 就能轻松完成证明。 *)

  destruct m eqn:E.
  - reflexivity.
  - reflexivity.
Qed.

(* ################################################################# *)
(** * 对复合表达式使用 [destruct] *)

(** 我们见过许多用 [destruct] 对变量值做分类讨论的例子。
    有时还需要根据某个【表达式】的结果分类讨论，
    这同样可以用 [destruct] 完成。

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

(** 上面的证明展开 [sillyfun] 后会卡在
    [if (n =? 3) then ... else ...] 上。
    但 [n] 要么等于 [3]，要么不等于，
    因此可以用 [destruct (eqb n 3)] 分别讨论这两种情况。

    一般而言，[destruct] 策略可对任意计算的结果做分类讨论。
    若 [e] 是类型为某个归纳定义类型 [T] 的表达式，
    则对 [T] 的每个构造子 [c]，[destruct e] 都会生成一个子目标，
    其中 [e] 的所有出现（无论是在目标中还是在语境中）都被替换为 [c]。 *)

(** **** 练习： 3 stars，标准 (combine_split)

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

(** 请证明 [split] 与 [combine] 在下述意义下互为逆： *)

Theorem combine_split : forall X Y (l : list (X * Y)) l1 l2,
  split l = (l1, l2) ->
  combine l1 l2 = l.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** [destruct] 的 [eqn:] 部分是可选的。
    虽然为了便于文档记录，我们多数时候会写上它，但通常省略也无妨。

    不过有一个它【不能】省略的场合：用 [destruct] 解构复合表达式。
    此时 [eqn:] 记录的信息可能至关重要；
    一旦省略，[destruct] 就可能抹掉完成证明所需的信息。

    例如，假设函数 [sillyfun1] 定义如下： *)

Definition sillyfun1 (n : nat) : bool :=
  if n =? 3 then true
  else if n =? 5 then true
  else false.

(** 现在，假设要让 Rocq 相信：[sillyfun1 n] 只有在 [n] 为奇数时
    才为 [true]。若像下面这样开始证明（[destruct] 不带 [eqn:]）…… *)

Theorem sillyfun1_odd_FAILED : forall (n : nat),
  sillyfun1 n = true ->
  odd n = true.
Proof.
  intros n eq. unfold sillyfun1 in eq.
  destruct (n =? 3).
  (* 卡住了…… *)
Abort.

(** ……则此时我们就会卡住，因为语境中没有足够的信息来证明目标！
    问题在于 [destruct] 所做的【替换|Substitution】相当粗暴：
    本例中它会把 [n =? 3] 的每一处【出现|Occurrence】都丢掉，
    而我们需要保留关于这个表达式以及它是如何被解构的某种记录，
    因为我们要能推理：既然在这个分类讨论分支中假定 [n =? 3 = true]，
    那么必有 [n = 3]，从而 [n] 是奇数。

    我们希望的是：替换掉 [n =? 3] 所有已有的出现，
    同时向语境添加一个记录当前分支的等式。
    这正是 [eqn:]【限定符|Qualifier】的作用。 *)

Theorem sillyfun1_odd : forall (n : nat),
  sillyfun1 n = true ->
  odd n = true.
Proof.
  intros n eq. unfold sillyfun1 in eq.
  destruct (n =? 3) eqn:Heqe3.
  (* 现在的情形与前面卡住时相同，只是语境多了一条相等假设，
     而这正是继续推进所需的。 *)
    - (* e3 = true *) apply eqb_true in Heqe3.
      rewrite -> Heqe3. reflexivity.
    - (* e3 = false *)
     (* 当推理进行到函数体中的第二个相等测试时，我们同样可以使用
        [eqn:] 来完成证明。 *)
      destruct (n =? 5) eqn:Heqe5.
        + (* e5 = true *)
          apply eqb_true in Heqe5.
          rewrite -> Heqe5. reflexivity.
        + (* e5 = false *) discriminate eq.  Qed.

(** **** 练习： 2 stars，标准 (destruct_eqn_practice) *)
Theorem bool_fn_applied_thrice :
  forall (f : bool -> bool) (b : bool),
  f (f (f b)) = f b.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 复习 *)

(** 现在我们已经讨论过 Rocq 中许多最基本的策略。
    后续章节还会再介绍一些，之后还会看到更强大的【自动化】策略，
    让 Rocq 帮我们处理底层细节。不过基本上，完成工作所需的东西已经齐备了。

    下面是我们已经见过的：

      - [intros]：把假设、变量从目标移到语境

      - [reflexivity]：结束证明（当目标形如 [e = e] 时）

      - [apply]：用假设、引理或构造子证明目标

      - [apply... in H]：把假设、引理或构造子应用到语境中的某个假设上
        （正向推理）

      - [apply... with...]：显式指定无法由模式匹配确定的变量的值

      - [specialize (H ...)]：通过固定某个假设的部分变量来将其特殊化

      - [simpl]：化简目标中的计算

      - [simpl in H]：……或假设中的计算

      - [rewrite]：用等式假设（或引理）改写目标

      - [rewrite ... in H]：……或改写假设

      - [symmetry]：把形如 [t=u] 的目标变成 [u=t]

      - [symmetry in H]：把形如 [t=u] 的假设变成 [u=t]

      - [transitivity y]：通过证明两个新子目标 [x=y] 和 [y=z]
        来证明目标 [x=z]

      - [unfold]：在目标中把已定义的常量替换为其右侧

      - [unfold... in H]：……或在假设中替换

      - [destruct... as...]：对归纳定义类型的值做分类讨论

      - [destruct... eqn:...]：指定要添加到语境的等式名称，
        以记录分类讨论的结果

      - [induction... as...]：对归纳定义类型的值做归纳

      - [injection... as...]：对归纳定义类型的值之间的等式，
        依据单射性推理

      - [discriminate]：对归纳定义类型的值之间的等式，
        依据构造子的不相交性推理

      - [replace x with y]：在当前目标中把 [x] 处处替换为 [y]，
        并产生子目标 [x = y]

      - [assert (H: e)]（或 [assert (e) as H]）：
        引入一个「局部引理」[e]，并称之为 [H]

      - [generalize dependent x]：把变量 [x]（以及任何依赖于它的内容）
        从语境移回目标公式中，成为显式假设

      - [f_equal]：把形如 [f x = f y] 的目标变成 [x = y] *)

(* ################################################################# *)
(** * 附加练习 *)

(** **** 练习： 3 stars，标准 (eqb_sym) *)
Theorem eqb_sym : forall (n m : nat),
  (n =? m) = (m =? n).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级，可选 (eqb_sym_informal)

    请给出与上面形式化证明相对应的非形式化证明：

   【定理】：对任意 [nat] [n] [m]，[(n =? m) = (m =? n)]。

   【证明】： *)
   (* 在这里填写

    [] *)

(** **** 练习： 3 stars，标准，可选 (eqb_trans) *)
Theorem eqb_trans : forall n m p,
  n =? m = true ->
  m =? p = true ->
  n =? p = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (split_combine)

    在上面的练习中，我们证明了 [combine] 是 [split] 的逆。
    请用一个断言 [split] 是 [combine] 的逆的性质，
    补全下面的 [split_combine_statement] 定义，然后证明该性质成立。

    提示：看一看 [Poly] 中 [combine] 的定义。
    你的性质需要考虑 [combine] 在【基本情况|Base Case】中的行为：
    在基本情况中它可能会丢弃一些【列表元素|List Element】。 *)

Definition split_combine_statement : Prop
  (* （「[: Prop]」表示我们在这里给一个逻辑命题命名。） *)
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Theorem split_combine : split_combine_statement.
Proof.
(* 在这里填写 *) Admitted.

(* 不要修改下面这行： *)
Definition manual_grade_for_split_combine : option (nat*string) := None.
(** [] *)

(** **** 练习： 3 stars，高级 (filter_exercise) *)
Theorem filter_exercise : forall (X : Type) (test : X -> bool)
                                 (x : X) (l lf : list X),
  filter test l = x :: lf ->
  test x = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，高级，特别有用 (forall_exists_challenge)

    定义两个递归函数 [forallb] 和 [existsb]。
    前者检查列表中是否每个元素都满足给定的谓词：

      forallb odd [1;3;5;7;9] = true
      forallb negb [false;false] = true
      forallb even [0;2;4;5] = false
      forallb (eqb 5) [] = true

    后者检查列表中是否存在满足给定谓词的元素：

      existsb (eqb 5) [0;2;3;6] = false
      existsb (andb true) [true;true;false] = true
      existsb odd [1;0;0;0;0;3] = true
      existsb even [] = false

    接着用 [forallb] 和 [negb] 定义 [existsb] 的非递归版本，
    称为 [existsb']。

    最后证明定理 [existsb_existsb']，说明 [existsb'] 与 [existsb] 行为相同。 *)

Fixpoint forallb {X : Type} (test : X -> bool) (l : list X) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_forallb_1 : forallb odd [1;3;5;7;9] = true.
Proof. (* 在这里填写 *) Admitted.

Example test_forallb_2 : forallb negb [false;false] = true.
Proof. (* 在这里填写 *) Admitted.

Example test_forallb_3 : forallb even [0;2;4;5] = false.
Proof. (* 在这里填写 *) Admitted.

Example test_forallb_4 : forallb (eqb 5) [] = true.
Proof. (* 在这里填写 *) Admitted.

Fixpoint existsb {X : Type} (test : X -> bool) (l : list X) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_existsb_1 : existsb (eqb 5) [0;2;3;6] = false.
Proof. (* 在这里填写 *) Admitted.

Example test_existsb_2 : existsb (andb true) [true;true;false] = true.
Proof. (* 在这里填写 *) Admitted.

Example test_existsb_3 : existsb odd [1;0;0;0;0;3] = true.
Proof. (* 在这里填写 *) Admitted.

Example test_existsb_4 : existsb even [] = false.
Proof. (* 在这里填写 *) Admitted.

Definition existsb' {X : Type} (test : X -> bool) (l : list X) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Theorem existsb_existsb' : forall (X : Type) (test : X -> bool) (l : list X),
  existsb test l = existsb' test l.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* 2026-12-03 20:26 *)
