(** * IndPrinciples: 归纳法则 *)

(** 每当我们声明一个新的 [Inductive] 数据类型时，Rocq 都会
    自动为该类型生成一个【归纳法则|Induction Principle】。
    这条归纳法则与其他定理别无二致：若 [t] 是归纳定义的，
    则对应的归纳法则名为 [t_ind]。 *)

Set Warnings "-notation-overridden".
From LF Require Export ProofObjects.

(* ################################################################# *)
(** * 基础 *)

(** 下面是自然数的归纳法则： *)

Check nat_ind :
  forall P : nat -> Prop,
    P 0 ->
    (forall n : nat, P n -> P (S n)) ->
    forall n : nat, P n.

(** 用自然语言来说：假设 [P] 是自然数的一个【性质|Property】，
      即对每个 [n]，[P n] 是一个 [Prop]。要证明 [P n]
      对所有 [n] 成立，只需证明：

      - [P] 对 [0] 成立
      - 对任意 [n]，若 [P] 对 [n] 成立，则 [P] 对 [S n] 成立。 *)

(** [induction] 策略只是一层简单的封装，核心是执行 [apply t_ind]。
    为了更清楚地理解这一点，让我们试着不用 [induction]，
    直接用 [apply nat_ind] 来完成一些证明。
    例如，下面是我们在 [Induction] 一章中见过的某个定理的
    另一种证明。 *)

Theorem mul_0_r' : forall n:nat,
  n * 0 = 0.
Proof.
  apply nat_ind.
  - (* n = O *) reflexivity.
  - (* n = S n' *) simpl. intros n' IHn'. rewrite -> IHn'.
    reflexivity.  Qed.

(** 这个证明与之前的证明基本一致，仅有几处细微差别。

    首先，在归纳步骤（[S] 情形）中，我们须手动完成一些通常由
    [induction] 自动处理的簿记工作（即 [intros]）。

    其次，应用 [nat_ind] 之前，我们没有把 [n] 引入语境。
    [nat_ind] 的结论是一个带量词的公式。[apply] 要求结论与
    目标形状精确匹配，量词也须一致。相比之下，[induction]
    既可用于语境中的变量，也可用于目标中带量词的变量。

    第三，使用 [apply] 时须手动给出归纳法则的名称，而
    [induction] 会自行查找。

    这些便利之处使 [induction] 在实践中比直接应用 [nat_ind]
    之类的归纳法则更顺手。不过，抛开这些簿记工作，我们本质上
    就是在应用 [nat_ind]。 *)

(** **** 练习： 2 stars，标准 (plus_one_r')

    请不要使用 [induction] 策略来完成这个证明。 *)

Theorem plus_one_r' : forall n:nat,
  n + 1 = S n.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** Rocq 为每个用 [Inductive] 定义的数据类型生成归纳法则，
    非递归类型也不例外。非递归类型的性质本可用别的方式证明，
    无需归纳。但对它们而言，归纳法则仍有意义：它给出了一种
    方法，用来证明某个性质对该类型的所有值都成立。 *)

(** 这些生成的法则遵循类似的模式。若用构造子
    [c1] ... [cn] 定义类型 [t]，则 Rocq 会生成形如下面的定理：

    t_ind : forall P : t -> Prop,
              ... case for c1 ... ->
              ... case for c2 ... -> ...
              ... case for cn ... ->
              forall n : t, P n

    每个情形的具体形状取决于对应构造子的参数。 *)

(** 在尝试写出一般规则之前，让我们先看更多示例。
    首先是一个构造子不带参数的示例： *)

Inductive time : Type :=
  | day
  | night.

Check time_ind :
  forall P : time -> Prop,
    P day ->
    P night ->
    forall t : time, P t.

(** **** 练习： 1 star，标准，可选 (rgb)

    请写出 Rocq 将为下列数据类型生成的归纳法则。
    先在纸上或注释里写下答案，然后与 Rocq 打印的结果比较。 *)

Inductive rgb : Type :=
  | red
  | green
  | blue.
Check rgb_ind.
(** [] *)

(** 再看一个示例，这次其中一个构造子带有参数。 *)

Inductive natlist : Type :=
  | nnil
  | ncons (n : nat) (l : natlist).

Check natlist_ind :
  forall P : natlist -> Prop,
    P nnil  ->
    (forall (n : nat) (l : natlist),
        P l -> P (ncons n l)) ->
    forall l : natlist, P l.

(** 一般而言，归纳类型 [t] 自动生成的归纳法则按如下方式构成：

    - 每个构造子 [c] 生成法则中的一个情形。
    - 若 [c] 不带参数，该情形为：

      「P 对 c 成立」

    - 若 [c] 带参数 [x1:a1] ... [xn:an]，该情形为：

      「对所有 x1:a1 ... xn:an，
          若 [P] 对每个类型为 [t] 的参数都成立，
          则 [P] 对 [c x1 ... xn] 成立」

      不过这略微简化了实际情况：关于 [P] 对类型为 [t] 的参数 [x]
      成立的假设，实际上紧跟在 [x] 的量化之后。
*)

(** 例如，假设我们把 [natlist] 的定义写得稍有不同： *)

Inductive natlist' : Type :=
  | nnil'
  | nsnoc (l : natlist') (n : nat).

(** 现在，[nsnoc] 的归纳法则情形与先前 [ncons] 的略有不同： *)

Check natlist'_ind :
  forall P : natlist' -> Prop,
    P nnil' ->
    (forall l : natlist', P l -> forall n : nat, P (nsnoc l n)) ->
    forall n : natlist', P n.

(** **** 练习： 2 stars，标准 (booltree_ind)

    下面是一种二叉树的类型，每个叶子和分支都带有一个布尔值。 *)

Inductive booltree : Type :=
  | bt_empty
  | bt_leaf (b : bool)
  | bt_branch (b : bool) (t1 t2 : booltree).

(** [booltree] 的归纳法则是什么？你当然可以直接问 Rocq，但请尽量先
   别这么做，自己在纸上写下来。然后查看下面 [booltree_ind_type] 的
   定义：它有三处空缺，由此处与该定义之间的几个定义填补。
   请根据你在纸上写下的内容补全那些定义。 *)

Definition booltree_property_type : Type := booltree -> Prop.

Definition base_case (P : booltree_property_type) : Prop
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition leaf_case (P : booltree_property_type) : Prop
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition branch_case (P : booltree_property_type) : Prop
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition booltree_ind_type :=
  forall (P : booltree_property_type),
    base_case P ->
    leaf_case P ->
    branch_case P ->
    forall (b : booltree), P b.

(** 现在证明下面这个定理，检查你的答案是否正确。
    若答案正确，只用一个策略就能完成：[exact booltree_ind]。
    之所以可行，是因为自动生成的归纳法则 [booltree_ind]
    与你刚刚定义的类型相同。 *)

Theorem booltree_ind_type_correct : booltree_ind_type.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (toy_ind)

    下面是一个玩具类型的归纳法则：

  forall P : Toy -> Prop,
    (forall b : bool, P (con1 b)) ->
    (forall (n : nat) (t : Toy), P t -> P (con2 n t)) ->
    forall t : Toy, P t

    请给出 [Toy] 的一个 [Inductive] 定义，使得 Rocq 生成的归纳法则
    正是上面给出的那个： *)

Inductive Toy : Type :=
  (* 在这里填写 *)
.

(** 请证明下面的定理以验证你的定义。
    你可以用所定义的两个构造子实例化 [f] 和 [g]，
    然后直接用 [exact Toy_ind] 完成证明。与上一个练习一样，
    之所以可行，是因为自动生成的归纳法则 [Toy_ind]
    与该定理具有相同的类型。 *)

Theorem Toy_correct : exists f g,
  forall P : Toy -> Prop,
    (forall b : bool, P (f b)) ->
    (forall (n : nat) (t : Toy), P t -> P (g n t)) ->
    forall t : Toy, P t.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 多态 *)

(** 那么多态数据类型呢？

    多态列表的归纳定义

      Inductive list (X:Type) : Type :=
        | nil : list X
        | cons : X -> list X -> list X.

    与 [natlist] 非常相似。主要区别在于，整个定义关于集合 [X]
    进行了【参数化|Parameterized】：我们定义了
    一【族|Family】归纳类型 [list X]，每个 [X] 对应一个。
    （请注意，无论 [list] 出现在声明体的何处，它总是应用于参数 [X]。）
*)

(**  归纳法则同样对 [X] 参数化：

      list_ind :
        forall (X : Type) (P : list X -> Prop),
           P [] ->
           (forall (x : X) (l : list X), P l -> P (x :: l)) ->
           forall l : list X, P l

    请注意，【整个】归纳法则都对 [X] 参数化。
    [list_ind] 可以看作一个多态函数：应用于类型 [X] 时，
    它返回特化到类型 [list X] 的归纳法则。 *)

(** **** 练习： 1 star，标准，可选 (tree)

    请写出 Rocq 将为下列数据类型生成的归纳法则。
    并将你的答案与 Rocq 打印的结果比较。 *)

Inductive tree (X:Type) : Type :=
  | leaf (x : X)
  | node (t1 t2 : tree X).
Check tree_ind.
(** [] *)

(** **** 练习： 1 star，标准，可选 (mytype)

    请找出能导出下列归纳法则的归纳定义：

      mytype_ind :
        forall (X : Type) (P : mytype X -> Prop),
            (forall x : X, P (constr1 X x)) ->
            (forall n : nat, P (constr2 X n)) ->
            (forall m : mytype X, P m ->
               forall n : nat, P (constr3 X m n)) ->
            forall m : mytype X, P m
*)
(** [] *)

(** **** 练习： 1 star，标准，可选 (foo)

    请找出能导出下列归纳法则的归纳定义：

      foo_ind :
        forall (X Y : Type) (P : foo X Y -> Prop),
             (forall x : X, P (bar X Y x)) ->
             (forall y : Y, P (baz X Y y)) ->
             (forall f1 : nat -> foo X Y,
               (forall n : nat, P (f1 n)) -> P (quux X Y f1)) ->
             forall f2 : foo X Y, P f2
*)
(** [] *)

(** **** 练习： 1 star，标准，可选 (foo')

    请考虑下列归纳定义： *)

Inductive foo' (X:Type) : Type :=
  | C1 (l : list X) (f : foo' X)
  | C2.

(** Rocq 会为 [foo'] 生成什么归纳法则？（填写空白，
    然后用 Rocq 检查你的答案。）

     foo'_ind :
        forall (X : Type) (P : foo' X -> Prop),
              (forall (l : list X) (f : foo' X),
                    _______________________ ->
                    _______________________   ) ->
             ___________________________________________ ->
             forall f : foo' X, ________________________
*)

(** [] *)

(* ################################################################# *)
(** * 归纳假设 *)

(** 「归纳假设」这个说法在这幅图景中处于什么位置？

    自然数的归纳法则

       forall P : nat -> Prop,
            P 0  ->
            (forall n : nat, P n -> P (S n))  ->
            forall n : nat, P n

   是一条对所有命题 [P] 都成立的通用陈述（更严格地说，是对所有
   以数 [n] 索引的命题【族|Family】[P] 成立）。每次我们使用这条
   法则时，都是在把 [P] 取为某个类型为 [nat -> Prop] 的表达式。

   我们可以通过给这个表达式命名，使归纳证明更加显式。例如，
   我们不必把定理 [mul_0_r] 陈述为「[forall n, n * 0 = 0]」，
   而可以写成「[forall n, P_m0r n]」，其中 [P_m0r] 定义如下…… *)

Definition P_m0r (n:nat) : Prop :=
  n * 0 = 0.

(** ……或者等价地： *)

Definition P_m0r' : nat -> Prop :=
  fun n => n * 0 = 0.

(** 现在更容易看出 [P_m0r] 在证明中出现的位置。 *)

Theorem mul_0_r'' : forall n:nat,
  P_m0r n.
Proof.
  apply nat_ind.
  - (* n = O *) reflexivity.
  - (* n = S n' *)
    (* 请注意此刻的证明状态！ *)
    intros n IHn.
    unfold P_m0r in IHn. unfold P_m0r. simpl. apply IHn. Qed.

(** 这种额外的命名步骤平时不会用，但在一两个示例中
    显式地做一次很有帮助：它让我们确切看见归纳假设是什么。
    若通过对 [n] 归纳来证明 [forall n, P_m0r n]
    （用 [induction] 或 [apply nat_ind]），会看到第一个
    子目标要求证明 [P_m0r 0]（「[P] 对零成立」）。
    第二个子目标要求证明
    [forall n', P_m0r n' -> P_m0r (S n')]，即「若 [P] 对
    [n'] 成立，则对 [S n'] 成立」，也可以说「[P] 在 [S] 下
    保持不变」。【归纳假设|Induction Hypothesis】是后一蕴含式的
    前提：假设 [P] 对 [n'] 成立。证明 [P] 对 [S n'] 成立时，
    我们可以使用它。 *)

(* ################################################################# *)
(** * 关于 [induction] 策略的更多内容 *)

(** [induction] 策略实际上比我们上面讨论的还做了更多底层的
    簿记工作。

    回想自然数归纳法则的非形式化陈述：
      - 若 [P n] 是涉及自然数 n 的某个命题，而我们想表明
        P 对【所有】数 n 都成立，可以这样推理：
          - 表明 [P O] 成立
          - 表明若 [P n'] 成立，则 [P (S n')] 也成立
          - 得出结论：[P n] 对所有 n 成立。
    因此，证明以 [intros n] 加 [induction n] 开头时，
    我们先让 Rocq 考虑一个【特定的】[n]（把它引入语境），
    再让它用归纳证明关于【所有】数的结论。
*)

(**  在这种情形下，Rocq 在内部把我们归纳所用的变量
    「重新一般化（re-generalize）」。例如，在我们最初证明
    [plus] 满足结合律时…… *)

Theorem add_assoc' : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
  (* ……首先，我们把全部 3 个变量引入语境，这相当于说
     「考虑任意的 [n]、[m] 和 [p]……」 *)
  intros n m p.
  (* ……现在，我们用 [induction] 策略来证明 [P n]
     （即 [n + (m + p) = (n + m) + p]）对【所有】[n] 成立，
     因而也对当前语境中那个特定的 [n] 成立。 *)
  induction n as [| n'].
  - (* n = O *) reflexivity.
  - (* n = S n' *)
    simpl. rewrite -> IHn'. reflexivity.  Qed.

(** 对目标中带量词的变量应用 [induction] 同样可行。 *)

Theorem add_comm' : forall n m : nat,
  n + m = m + n.
Proof.
  induction n as [| n'].
  - (* n = O *) intros m. rewrite -> add_0_r. reflexivity.
  - (* n = S n' *) intros m. simpl. rewrite -> IHn'.
    rewrite <- plus_n_Sm. reflexivity.  Qed.

(** 请注意，[induction n] 之后 [m] 仍绑定在目标中。
    我们归纳证明的是一个以 [forall m] 开头的陈述。

    若对目标中排在【其他】量词【之后】量化的变量执行
    [induction]，则该策略会自动把那些量词绑定的变量
    引入语境。 *)

Theorem add_comm'' : forall n m : nat,
  n + m = m + n.
Proof.
  (* 这次让我们对 [m] 而非 [n] 做归纳…… *)
  induction m as [| m']. (* [n] 已经引入到语境中了 *)
  - (* m = O *) simpl. rewrite -> add_0_r. reflexivity.
  - (* m = S m' *) simpl. rewrite <- IHm'.
    rewrite <- plus_n_Sm. reflexivity.  Qed.

(** **** 练习： 1 star，标准，可选 (plus_explicit_prop)

    请以与上面 [mul_0_r''] 相同的风格重写 [add_assoc'] 和
    [add_comm'] 及其证明。对每个定理，为归纳所证的命题给出
    一个显式的 [Definition]，再用这个已定义的命题陈述定理
    并写出证明。 *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 命题的归纳法则 *)

(** 命题的归纳定义也会使 Rocq 生成归纳法则。例如，
    回想 [IndProp] 中的命题 [ev]： *)

Print ev.

(* ===>

  Inductive ev : nat -> Prop :=
  | ev_0 : ev 0
  | ev_SS : forall n : nat, ev n -> ev (S (S n)))

*)

Check ev_ind :
  forall P : nat -> Prop,
    P 0 ->
    (forall n : nat, ev n -> P n -> P (S (S n))) ->
    forall n : nat, ev n -> P n.

(** 用自然语言来说，[ev_ind] 表述的是：假设 [P] 是自然数的
    一个性质。要表明每当 [n] 是偶数时 [P n] 成立，只需证明：

      - [P] 对 [0] 成立，

      - 对任意 [n]，若 [n] 是偶数且 [P] 对 [n] 成立，则 [P]
        对 [S (S n)] 成立。 *)

(** 正如预期，可以直接应用 [ev_ind]，不必用
    [induction]。例如，可以用它表明 [ev']（我们在
    [IndProp] 练习中见过的那个略显笨拙的偶性
    备选定义）与更简洁的归纳定义 [ev] 等价： *)

Inductive ev' : nat -> Prop :=
  | ev'_0 : ev' 0
  | ev'_2 : ev' 2
  | ev'_sum n m (Hn : ev' n) (Hm : ev' m) : ev' (n + m).

Theorem ev_ev' : forall n, ev n -> ev' n.
Proof.
  apply ev_ind.
  - (* ev_0 *)
    apply ev'_0.
  - (* ev_SS *)
    intros m Hm IH.
    apply (ev'_sum 2 m).
    + apply ev'_2.
    + apply IH.
Qed.

(** [Inductive] 定义的精确形式会影响 Rocq 生成的归纳法则。 *)

Inductive le1 : nat -> nat -> Prop :=
  | le1_n : forall n, le1 n n
  | le1_S : forall n m, (le1 n m) -> (le1 n (S m)).

Notation "m <=1 n" := (le1 m n) (at level 70).

(** 这个定义可以稍作精简。左侧参数 [n] 在定义中处处
    相同，因此可以将其作为整个定义的「一般参数」，
    而非每个构造子的参数。 *)

Inductive le2 (n:nat) : nat -> Prop :=
  | le2_n : le2 n n
  | le2_S m (H : le2 n m) : le2 n (S m).

Notation "m <=2 n" := (le2 m n) (at level 70).

(** 第二个定义更好，尽管它看起来不那么对称。
    为什么？因为它给了我们一条更简单的归纳法则。 *)

Check le1_ind :
  forall P : nat -> nat -> Prop,
    (forall n : nat, P n n) ->
    (forall n m : nat, n <=1 m -> P n m -> P n (S m)) ->
    forall n n0 : nat, n <=1 n0 -> P n n0.

Check le2_ind :
  forall (n : nat) (P : nat -> Prop),
    P n ->
    (forall m : nat, n <=2 m -> P m -> P (S m)) ->
    forall n0 : nat, n <=2 n0 -> P n0.

(* ################################################################# *)
(** * 命题归纳法则的另一种形式（可选） *)

(** Rocq 为 [ev] 生成的归纳法则对自然数 [n] 参数化。
    它本还可以对 [n] 是偶数的证据参数化，那样会得到如下
    归纳法则：

    forall P : (forall n : nat, ev'' n -> Prop),
      P O ev_0 ->
      (forall (m : nat) (E : ev'' m),
        P m E -> P (S (S m)) (ev_SS m E)) ->
      forall (n : nat) (E : ev'' n), P n E
*)

(**   ……因为：

     - [ev] 由数 [n] 索引：每个 [ev] 对象 [E] 都是某个特定
       数 [n] 为偶数的证据。因此命题 [P] 同时由 [n] 和 [E]
       参数化。这条归纳法则可用来证明同时涉及一个偶数
       及其偶性证据的断言。

     - 给出偶性证据有两种方式（[even] 有两个构造子），
       应用这条归纳法则会生成两个子目标：

         - 我们必须证明 [P] 对 [O] 和 [ev_0] 成立。

         - 我们必须证明：每当 [m] 是偶数且 [E] 是其偶性的
           证据时，若 [P] 对 [m] 和 [E] 成立，则它也对
           [S (S m)] 和 [ev_SS m E] 成立。

     - 若能证明这些子目标，则归纳法则告诉我们 [P] 对【所有】
       偶数 [n] 及其偶性证据 [E] 都成立。

    这比我们通常所需或所愿的更为灵活：它允许我们证明涉及
    偶性【证据】性质的逻辑断言，但我们真正关心的只是证明
    偶【数】的性质，即关于数的断言，而非关于证据的断言。
    因此，若有一条归纳法则只对 [n] 参数化，且结论为 [P]
    对所有偶数 [n] 成立，则会方便得多：

       forall P : nat -> Prop,
         ... ->
       forall n : nat,
         even n -> P n

    这就是 Rocq 实际生成我们先前看到的 [ev_ind] 的原因。 *)

(* ################################################################# *)
(** * 形式化与非形式化的归纳证明 *)

(** 问：命题 [P] 的形式化证明，与同一命题 [P] 的非形式化证明
    之间是什么关系？

    答：后者应当【教给】读者写出前者所需的一切。

    问：这需要多少细节？

    不幸的是，并没有唯一正确的答案；相反，存在一系列选择。

    在一个极端，我们几乎可以把整个形式化证明交给读者
    （「非形式化」的证明不过是把形式化证明转述成文字）。
    这或许能让读者自行重现形式化证明，但很可能并没有
    【教给】他们多少东西。

    在另一个极端，我们可以说：「这个定理是真的；只要你
    思考得足够深入，就能自己弄清为什么。」这也不是好的
    教学方法。写证明常需要对所证对象有重要洞察，而多数
    读者还没重新发现这些洞察，就会放弃。

    中间是中庸之道：给出包含所有关键洞察的证明，免得读者
    像我们当初那样辛苦寻找；对较为常规的部分只给出高层提示，
    例如归纳假设说了什么、每个情形要表明什么，免得读者
    花太多时间重建它们；同时细节又不要多到掩盖主要思想。

    既然本章大部分时间都在「掀开引擎盖」查看形式化的归纳证明，
    现在正是谈谈【非形式化】归纳证明的好时机。

    现实中的书面证明，风格跨度很大：从极其冗长繁琐的学究体，
    到极其简短的电报体都有。理想状态介于两者之间，但在初学
    这种证明风格时，从偏繁琐的一端入手更好。此外，学习阶段
    有个明确的参照标准也很有帮助。为此，我们给出两份
    【模板|Template】：一份用于对【数据】的归纳（归纳对象位于
    [Type]），另一份用于对【证据】的归纳（归纳定义的对象位于
    [Prop]）。 *)

(* ================================================================= *)
(** ** 对归纳定义的集合归纳 *)

(** 【模板】：

       - 【定理】：形如「对所有 [n:S]，[P(n)]」的全称量化命题，
         其中 [S] 是某个归纳定义的集合。

         【证明】：对 [n] 归纳。

           <为 [S] 的每个构造子 [c] 列出一个情形……>

           - 假设 [n = c a1 ... ak]，其中 <……此处为每个
             类型为 [S] 的 [a] 陈述归纳假设（若有）>。
             我们必须表明 <……此处重述 [P(c a1 ... ak)]>。

             <继续证明 [P(n)] 以完成该情形……>

           - <其他情形类似……>                        []

    【举例】：

      - 【定理】：对所有集合 [X]、列表 [l : list X] 和数 [n]，
        若 [length l = n]，则 [index (S n) l = None]。

        【证明】：对 [l] 归纳。

        - 假设 [l = []]。我们必须对所有数 [n] 表明，
          若 [length [] = n]，则 [index (S n) [] = None]。

          这可由 [index] 的定义直接得出。

        - 假设对某个 [x] 和 [l'] 有 [l = x :: l']，且对任意
          数 [n']，[length l' = n'] 蕴含
          [index (S n') l' = None]。我们必须对所有 [n] 表明，
          若 [length (x::l') = n]，则
          [index (S n) (x::l') = None]。

          设 [n] 是满足 [length l = n] 的数。由于

            length l = length (x::l') = S (length l'),

          只需表明

            index (S (length l')) l' = None.

          但这可由归纳假设直接得出，只要把 [n'] 取为
          [length l']。  [] *)

(* ================================================================= *)
(** ** 对归纳定义的命题归纳 *)

(** 由于归纳定义的证明对象常被称为「导出树（derivation trees）」，
    这种形式的证明也称为【对导出式归纳|Induction on Derivations】。

    【模板】：

       - 【定理】：形如「[Q -> P]」的命题，其中 [Q] 是某个归纳
         定义的命题（更一般地，「对所有 [x] [y] [z]，
         [Q x y z -> P x y z]」）

         【证明】：对 [Q] 的一个导出式归纳。<或者更一般地，
         「假设给定 [x]、[y] 和 [z]。通过对 [Q x y z]
         的导出式归纳，表明 [Q x y z] 蕴含 [P x y z]」……>

           <为 [Q] 的每个构造子 [c] 列出一个情形……>

           - 假设用于证明 [Q] 的最后一条规则是 [c]。那么
             <……此处陈述所有 [a] 的类型、由构造子定义得出的
             所有等式，以及每个类型为 [Q] 的 [a] 的归纳假设
             （若有）>。我们必须表明 <……此处重述 [P]>。

             <继续证明 [P] 以完成该情形……>

           - <其他情形类似……>                        []

    【举例】

       - 【定理】：[<=] 关系是传递的；即对所有数 [n]、
         [m] 和 [o]，若 [n <= m] 且 [m <= o]，则 [n <= o]。

         【证明】：对 [m <= o] 的一个导出式归纳。

           - 假设用于表明 [m <= o] 的最后一条规则是 [le_n]。
             那么 [m = o]，我们必须表明 [n <= m]，这由假设
             立即得出。

           - 假设用于表明 [m <= o] 的最后一条规则是 [le_S]。
             那么对某个满足 [m <= o'] 的 [o']，有 [o = S o']。
             我们必须表明 [n <= S o']。
             由归纳假设，[n <= o']。

             于是由 [le_S]，[n <= S o']。  [] *)

(* ################################################################# *)
(** * 归纳的显式证明对象 *)

(** 基于策略的证明通常更容易处理。但有时直接写出
    证明项也很方便，尤其是想让 Rocq 做点不太标准的事情时。 *)

(** 再回想 Rocq 从 [nat] 的 Inductive 声明自动生成的
    自然数归纳法则。 *)

Check nat_ind :
  forall P : nat -> Prop,
    P 0 ->
    (forall n : nat, P n -> P (S n)) ->
    forall n : nat, P n.

(** 这条归纳引理没有什么神奇之处：它只是另一条需要证明的
    Rocq 引理。Rocq 也会自动生成它的证明……  *)

Print nat_ind.

(** 我们可以更整洁地把它重写如下： *)
Fixpoint build_proof
         (P : nat -> Prop)
         (evPO : P 0)
         (evPS : forall n : nat, P n -> P (S n))
         (n : nat) : P n :=
  match n with
  | 0 => evPO
  | S k => evPS k (build_proof P evPO evPS k)
  end.

Definition nat_ind_tidy := build_proof.

(** 我们可以这样解读 [build_proof]：设有证据 [evPO]
    表明 [P] 在 0 上成立，证据 [evPS] 表明
    [forall n:nat, P n -> P (S n)]。那么可用递归函数
    [build_proof] 证明 [P] 对任意自然数 [n] 成立。
    该函数对 [n] 作模式匹配：

      - 若 [n] 是 0，[build_proof] 返回 [evPO]，表明 [P n]
        成立。

      - 若 [n] 是 [S k]，[build_proof] 对 [k] 递归调用自身，
        得到表明 [P k] 成立的证据。然后把 [evPS] 应用于
        该证据，表明 [P (S n)] 成立。 *)

(** 因此，递归函数 [build_proof] 对 [n] 作模式匹配，一路递归
    到 0，并在返回时逐步构造出证明。 *)

(** Rocq 实际生成的 [nat_ind] 用 [fix] 而非 [Fixpoint]
    定义递归函数 [F]。 *)

(** 借助 [induction] 策略的 [induction ... using ...] 变体，
    我们可以用手工编写的归纳法则代替自动生成的法则。 *)

Theorem mul_0_r''' : forall n:nat,
  n * 0 = 0.
Proof.
  induction n as [ | n' IHn'] using nat_ind_tidy.
  - reflexivity.
  - simpl. rewrite -> IHn'. reflexivity.
Qed.

(** 我们可以把这种证明 [nat_ind] 的方法稍加调整，用来
    证明【非标准】归纳法则。作为启发性示例，假设要证明下面
    这条引理。它把我们在 [IndProp] 中定义的谓词 [ev]
    与 [Basics] 中定义的 [even] 函数直接联系起来。 *)

Lemma even_ev : forall n: nat, even n = true -> ev n.
Proof.
  induction n; intros.
  - apply ev_0.
  - destruct n.
    + simpl in H. inversion H.
    + simpl in H.
      apply ev_SS.
Abort.

(** 尝试通过对 [n] 做标准归纳来证明时，[S (S n)] 情形会失败。
    归纳假设只给出关于 [S n] 的信息，这毫无用处。
    有各种变通办法。例如，【可以】通过对 [n] 做普通归纳
    来证明它（试试看！）：

    [Lemma even_ev' : forall n : nat,
     (even n = true -> ev n) /\ (even (S n) = true -> ev (S n))].

    但定义并证明一条「按两步走」的非标准归纳法则，
    能得到好得多的证明：
 *)

Definition nat_ind2 :
  forall (P : nat -> Prop),
  P 0 ->
  P 1 ->
  (forall n : nat, P n -> P (S(S n))) ->
  forall n : nat , P n :=
    fun P => fun P0 => fun P1 => fun PSS =>
      fix f (n:nat) := match n with
                         0 => P0
                       | 1 => P1
                       | S (S n') => PSS n' (f n')
                       end.

 (** 一旦掌握窍门，为这样的归纳法则写出显式证明项就非常直接。
     相比之下，用策略把它当作引理来证明反而远不如这样直观。

     [induction ... using] 策略变体提供了方便的方式，
     用来使用这类非标准归纳法则。 *)

Lemma even_ev : forall n, even n = true -> ev n.
Proof.
  intros.
  induction n as [ | |n'] using nat_ind2.
  - apply ev_0.
  - simpl in H.
    inversion H.
  - simpl in H.
    apply ev_SS.
    apply IHn'.
    apply H.
Qed.



(** **** 练习： 4 stars，标准 (t_tree)

    若我们按如下方式定义二叉树，用一个将节点的子树与值
    打包成元组的构造子，会怎样？ *)

Notation "( x , y , .. , z )" := (pair .. (pair x y) .. z) : core_scope.

Inductive t_tree (X : Type) : Type :=
| t_leaf
| t_branch : (t_tree X * X * t_tree X) -> t_tree X.

Arguments t_leaf {X}.
Arguments t_branch {X}.

(** 不幸的是，自动生成的归纳法则不如我们所需的那么强。
    它并没有为子树引入归纳假设。 *)

Check t_tree_ind.

(** 若想用归纳证明某件事，例如 [reflect] 是对合，
    这会让我们陷入困境。 *)

Fixpoint reflect {X : Type} (t : t_tree X) : t_tree X :=
  match t with
  | t_leaf => t_leaf
  | t_branch (l, v, r) => t_branch (reflect r, v, reflect l)
  end.

Theorem reflect_involution : forall (X : Type) (t : t_tree X),
    reflect (reflect t) = t.
Proof.
  intros X t. induction t.
  - reflexivity.
  - destruct p as [[l v] r]. simpl. Abort.

(** 我们会卡住，因为没有关于 [l] 和 [r] 的归纳假设。
    因此需要自定义一条归纳法则，并用它完成证明。

    首先，定义你要用的归纳法则的类型。答案可能不止一种。
    回想一下，可以在定义中使用 [match]。 *)

Definition better_t_tree_ind_type : Prop
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 其次，通过给出该类型的一个项来定义归纳法则。
    以上面关于 [nat] 的示例为范本。 *)

Definition better_t_tree_ind : better_t_tree_ind_type
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 最后，证明该定理。若 [induction...using] 报出
    「Cannot recognize an induction scheme」错误，不必担心。
    [induction] 策略对传入定理的形状很挑剔，却很少给出足以
    排查形状问题的提示。此时可以改用 [apply]，正如本章开头所见。 *)

Theorem reflect_involution : forall (X : Type) (t : t_tree X),
    reflect (reflect t) = t.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* 2026-12-06 15:03 *)
