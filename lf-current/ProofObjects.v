(** * ProofObjects: 证明对象与柯里-霍华德对应 *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From LF Require Export IndProp.

(** "算法是证明的计算性内容。"（Robert Harper） *)

(** 我们已经看到，Rocq 既有【编程】机制，
    也有【证明】这些程序之性质的机制。
    前者用 [nat] 或 [list] 之类归纳数据类型，以及这些类型上的函数；
    后者用归纳命题（如 [ev]）、蕴含、全称量化等等。
    迄今为止，我们大都把这些机制当作相当独立的东西来处理。
    对许多目的而言，这是很好的思考方式。
    但我们也已看到迹象表明 Rocq 的编程与证明设施密切相关。
    例如，关键字 [Inductive] 既用于声明数据类型也用于声明命题，
    [->] 既用于描述数据上函数的类型也用于逻辑蕴含。
    这不只是语法上的偶然！在 Rocq 中，程序与证明几乎是同一回事。
    本章将更细致地研究这一联系。

    我们已经见过基本思想：Rocq 中的可证性总是由【证据】见证。
    当我们构造基本命题的证明时，实际上是在构造一棵证据树，它可以
    被看作一种具体的数据结构。

    若命题是形如 [A -> B] 的蕴含，则其证明就是一个证据【变换器】，
    即把 A 的证据转换为 B 的证据的配方。因此在根本层面上，
    证明无非是操纵证据的程序。 *)

(** 问：若证据是数据，那么命题本身是什么？

    答：它们是类型！ *)

(** 再看一下 [ev] 性质的形式定义。 *)

Inductive ev : nat -> Prop :=
  | ev_0                       : ev 0
  | ev_SS (n : nat) (H : ev n) : ev (S (S n)).

(** 这里的 [:] 既可以读作「具有类型」，也可以读作「是……的证明」。
    例如，[ev] 定义中的第二行声明了 [ev_0 : ev 0]。
    与其说「[ev_0] 具有类型 [ev 0]」，不如说
    「[ev_0] 是 [ev 0] 的一个证明」。 *)

(** 类型与命题之间的这种双关，即 [:] 既表示「具有类型」，又表示
    「是……的证明」或「是……的证据」，称为
    【柯里-霍华德对应|Curry-Howard Correspondence】。
    它主张逻辑世界与计算世界之间存在深刻的联系：

                 命题  ~  类型
                 证明  ~  程序

    简史与现代阐述见 [Wadler 2015] (in Bib.v)。 *)

(** 这一联系能带来许多有用的洞见。首先，它让我们能自然地解释
    [ev_SS] 构造子的类型： *)

Check ev_SS
  : forall n,
      ev n ->
      ev (S (S n)).

(** 这句话也可以读作：「[ev_SS] 是一个构造子，它接受两个实参，
    即一个数 [n] 和命题 [ev n] 的证据，并产生命题 [ev (S (S n))]
    的证据」。 *)

(** 现在再看一个涉及 [ev] 的早期证明。 *)

Theorem ev_4 : ev 4.
Proof.
  apply ev_SS. apply ev_SS. apply ev_0. Qed.

(** 与普通数据值和函数一样，我们可以用 [Print] 命令查看该证明脚本
    所产生的【证明对象|Proof Object】。 *)

Print ev_4.
(* ===> ev_4 = ev_SS 2 (ev_SS 0 ev_0)
      : ev 4  *)

(** 事实上，也可以完全不需要证明脚本，直接写下这个证明对象： *)

Check (ev_SS 2 (ev_SS 0 ev_0))
  : ev 4.

(** 表达式 [ev_SS 2 (ev_SS 0 ev_0)] 用具体实参 [2] 和 [0]，
    连同其前提 [ev 2] 和 [ev 0] 的相应证明对象，
    来实例化参数化的构造子 [ev_SS]。
    换个角度，也可以把 [ev_SS] 看作原始的【证据构造子|Evidence Constructor】：
    当它应用于某个特定的数时，还想进一步应用于该数为偶数的证据。
    它的类型

      forall n, ev n -> ev (S (S n)),

    正表达了这一功能，正如多态类型 [forall X, list X] 表达了
    构造子 [nil] 可被看作从类型到该类型元素之空列表的函数。 *)

(** 我们在 [Logic] 章中见过：可以用函数应用语法实例化
    引理中的全称量化变量，也可以用它为这些引理要求成立的假设
    提供证据。例如： *)

Theorem ev_4': ev 4.
Proof.
  apply (ev_SS 2 (ev_SS 0 ev_0)).
Qed.

(* ################################################################# *)
(** * 证明脚本 *)

(** 我们一直在讨论的【证明对象】处于 Rocq 运作方式的核心。
    当 Rocq 执行证明脚本时，它内部其实是在逐步构造一个证明对象，
    该对象的类型正是所要证明的命题。
    [Proof] 与 [Qed] 之间的策略告诉它如何构造所需类型的项。
    要亲眼看到这一过程，可在下面策略证明的各个点上
    用 [Show Proof] 命令显示证明树的当前状态。 *)

Theorem ev_4'' : ev 4.
Proof.
  Show Proof.
  apply ev_SS.
  Show Proof.
  apply ev_SS.
  Show Proof.
  apply ev_0.
  Show Proof.
Qed.

(** 在任意时刻，Rocq 构造出的项都带有一个「洞」（这里用
    [?Goal] 等指示），并且它知道需要什么类型的证据来填补这个洞。

    每个洞对应一个子目标。当不再有子目标时，证明即告完成。
    此时，我们构造出的证据已按 [Theorem] 命令给出的名字存入
    全局语境。 *)

(** 策略证明很方便，但在 Rocq 中并非必需：原则上，我们总可以亲手
    构造所需证据。然后可以用 [Definition]（而非 [Theorem]）
    为该证据引入一个全局名字。 *)

Definition ev_4''' : ev 4 :=
  ev_SS 2 (ev_SS 0 ev_0).

(** 所有这些构造证明的不同方式，最终在全局环境中保存了完全相同的
    证据。 *)

Print ev_4.
(* ===> ev_4    =   ev_SS 2 (ev_SS 0 ev_0) : ev 4 *)
Print ev_4'.
(* ===> ev_4'   =   ev_SS 2 (ev_SS 0 ev_0) : ev 4 *)
Print ev_4''.
(* ===> ev_4''  =   ev_SS 2 (ev_SS 0 ev_0) : ev 4 *)
Print ev_4'''.
(* ===> ev_4''' =   ev_SS 2 (ev_SS 0 ev_0) : ev 4 *)

(** **** 练习： 2 stars，标准 (eight_is_even)

    给出一个策略证明和一个证明对象，表明 [ev 8]。 *)

Theorem ev_8 : ev 8.
Proof.
  (* 在这里填写 *) Admitted.

Definition ev_8' : ev 8
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(* ################################################################# *)
(** * 量词、蕴含、函数 *)

(** 在 Rocq 的计算宇宙（数据结构与程序所在之处）中，
    有两类值，其类型中带有箭头：
    一类是由 [Inductive] 归纳定义的数据类型所引入的【构造子】，
    另一类是【函数】。

    类似地，在 Rocq 的逻辑宇宙（进行证明之处）中，
    给出蕴含的证据也有两种方式：
    由 [Inductive] 归纳定义的命题所引入的构造子，以及……函数！ *)

(** 例如，考虑如下陈述： *)

Theorem ev_plus4 : forall n, ev n -> ev (4 + n).
Proof.
  intros n H. simpl.
  apply ev_SS.
  apply ev_SS.
  apply H.
Qed.

(** 对应 [ev_plus4] 的证明对象是什么？ *)

(** 我们要找的是一个【类型】为 [forall n, ev n -> ev (4 + n)] 的
    表达式，也就是一个【函数】，它接受两个实参（一个数、一份证据），
    并返回一份证据！

    它在这里： *)

Definition ev_plus4' : forall n, ev n -> ev (4 + n) :=
  fun (n : nat) => fun (H : ev n) =>
    ev_SS (S (S n)) (ev_SS n H).

(** 回顾 [fun n => blah] 意为「给定 [n] 产生 [blah] 的函数」，
    且 Rocq 把 [4 + n] 与 [S (S (S (S n)))] 视为同义。写出该定义的
    另一种等价方式是： *)

Definition ev_plus4'' (n : nat) (H : ev n)
                    : ev (4 + n) :=
  ev_SS (S (S n)) (ev_SS n H).

Check ev_plus4'' : forall n : nat, ev n -> ev (4 + n).

(** 当我们把 [ev_plus4] 所证明的命题看作函数类型时，会注意到
    一个有意思的地方：第二个实参的类型 [ev n] 提到了第一个实参
    [n] 的【值】。

    这类【依值类型|Dependent Type】在多数主流编程语言中都见不到，
    但在编程中也可以相当有用：过去几十年来，函数式编程社群的
    活跃景象正说明了这一点。 *)

(** 注意蕴含（[->]）与量化（[forall]）都对应证据上的函数。
    事实上，它们确实是同一回事：[->] 只是 [forall] 退化用法的
    简写，即无需给箭头左侧的类型起名字：

           forall (x:nat), nat
        =  forall (_:nat), nat
        =  nat          -> nat
*)

(** 例如，考虑如下命题： *)

Definition ev_plus2 : Prop :=
  forall n, forall (E : ev n), ev (n + 2).

(** 居留于该命题的证明项会是一个带两个实参的函数：
    一个数 [n]，以及 [n] 为偶数的某份证据 [E]。
    但证据的名字 [E] 在 [ev_plus2] 陈述的其余部分并未用到，
    所以费心为它编个名字有点傻。可以改用哑标识符 [_] 代替真名，
    写成这样： *)

Definition ev_plus2' : Prop :=
  forall n, forall (_ : ev n), ev (n + 2).

(** 或等价地，我们可以用更熟悉的方式书写： *)

Definition ev_plus2'' : Prop :=
  forall n, ev n -> ev (n + 2).

(** 一般而言，[P -> Q] 只是 [forall (_:P), Q] 的语法糖。 *)

(* ################################################################# *)
(** * 用策略编程 *)

(** 既然我们可以通过给出显式项而非执行策略脚本来构造证明，
    你也许会想知道：能否反过来，用策略而非写下显式项来
    构造【程序】呢？

    答案自然是肯定的！ *)

Definition add2 : nat -> nat.
intros n.
Show Proof.
apply S.
Show Proof.
apply S.
Show Proof.
apply n. Defined.

Print add2.
(* ==>
    add2 = fun n : nat => S (S n)
          : nat -> nat
*)

Compute add2 2.
(* ==> 4 : nat *)

(** 注意我们用 [.] 而非 [:=] 后接一个项来终止 [Definition]。
    这告诉 Rocq 进入【证明脚本模式】来构造类型 [nat -> nat] 的
    对象。另外，我们用 [Defined] 而非 [Qed] 终止证明；这使定义
    【透明】，从而可以像通常定义的函数一样用于计算。（用 [Qed]
    定义的对象在计算中是不透明的。）

    此特性主要用于书写带依值类型的函数，本书不会进一步探讨。但它
    确实说明了 Rocq 中基本思想的统一性与正交性。 *)

(* ################################################################# *)
(** * 逻辑联结词作为归纳类型 *)

(** 归纳定义足以表达我们迄今见过的大多数逻辑联结词。
    只有全称量化（蕴含作为其特殊情况）内置于 Rocq；其余全部由归纳定义。

    下面来看怎么做。 *)

Module Props.

(* ================================================================= *)
(** ** 合取 *)

(** 要证明 [P /\ Q] 成立，我们必须同时给出 [P] 和 [Q] 的证据。
    因此，把 [P /\ Q] 的证明对象定义为一对证明是合理的：一个给
    [P]，另一个给 [Q]。这导出如下定义。 *)

Module And.

Inductive and (P Q : Prop) : Prop :=
  | conj : P -> Q -> and P Q.

Arguments conj [P] [Q].

Notation "P /\ Q" := (and P Q) : type_scope.

(** 注意与 [Poly] 章给出的 [prod] 类型定义的相似之处；唯一
    区别是 [prod] 取 [Type] 实参，而 [and] 取 [Prop] 实参。 *)

Print prod.
(* ===>
   Inductive prod (X Y : Type) : Type :=
   | pair : X -> Y -> X * Y. *)

(** 这种相似性应能澄清为何 [destruct] 和 [intros] 模式可用于合取
    假设。分类讨论让我们考虑 [P /\ Q] 被证明的所有可能方式，
    这里只有一种（[conj] 构造子）。 *)

Theorem proj1' : forall P Q,
  P /\ Q -> P.
Proof.
  intros P Q HPQ. destruct HPQ as [HP HQ]. apply HP.
  Show Proof.
Qed.

(** 类似地，[split] 策略实际上适用于任何恰好有一个构造子的归纳
    定义命题。特别地，它适用于 [and]： *)

Lemma and_comm : forall P Q : Prop, P /\ Q <-> Q /\ P.
Proof.
  intros P Q. split.
  - intros [HP HQ]. split.
    + apply HQ.
    + apply HP.
  - intros [HQ HP]. split.
    + apply HP.
    + apply HQ.
Qed.

End And.

(** 这表明了 [and] 的归纳定义为何能像我们此前一直做的那样
    被策略操纵。我们也可以用它、通过模式匹配直接构造证明。
    例如： *)

Definition proj1'' P Q (HPQ : P /\ Q) : P :=
  match HPQ with
  | conj HP HQ => HP
  end.

Definition and_comm'_aux P Q (H : P /\ Q) : Q /\ P :=
  match H with
  | conj HP HQ => conj HQ HP
  end.

Definition and_comm' P Q : P /\ Q <-> Q /\ P :=
  conj (and_comm'_aux P Q) (and_comm'_aux Q P).

(** **** 练习： 2 stars，标准 (conj_fact)

    为下列命题构造一个证明对象。 *)

Definition conj_fact : forall P Q R, P /\ Q -> Q /\ R -> P /\ R
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(* ================================================================= *)
(** ** 析取 *)

(** 析取的归纳定义有两个构造子，分别对应析取的两边： *)

Module Or.

Inductive or (P Q : Prop) : Prop :=
  | or_introl : P -> or P Q
  | or_intror : Q -> or P Q.

Arguments or_introl [P] [Q].
Arguments or_intror [P] [Q].

Notation "P \/ Q" := (or P Q) : type_scope.

(** 这一声明解释了 [destruct] 策略在析取假设上的行为，因为生成的
    子目标与 [or_introl] 和 [or_intror] 构造子的形状相匹配。 *)

(** 再次地，也可以不借助策略，直接为涉及 [or] 的定理写下
    证明对象。 *)

Definition inj_l : forall (P Q : Prop), P -> P \/ Q :=
  fun P Q HP => or_introl HP.

Theorem inj_l' : forall (P Q : Prop), P -> P \/ Q.
Proof.
  intros P Q HP. left. apply HP.
  Show Proof.
Qed.

Definition or_elim : forall (P Q R : Prop), (P \/ Q) -> (P -> R) -> (Q -> R) -> R :=
  fun P Q R HPQ HPR HQR =>
    match HPQ with
    | or_introl HP => HPR HP
    | or_intror HQ => HQR HQ
    end.

Theorem or_elim' : forall (P Q R : Prop), (P \/ Q) -> (P -> R) -> (Q -> R) -> R.
Proof.
  intros P Q R HPQ HPR HQR.
  destruct HPQ as [HP | HQ].
  - apply HPR. apply HP.
  - apply HQR. apply HQ.
Qed.

End Or.

(** **** 练习： 2 stars，标准 (or_commut')

    为下列命题构造一个证明对象。 *)

Definition or_commut' : forall P Q, P \/ Q -> Q \/ P
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(* ================================================================= *)
(** ** 存在量化 *)

(** 要给出存在量词的证据，我们就把一个【见证|Witness】[x]，连同
    [x] 满足性质 [P] 的证明，打包在一起： *)

Module Ex.

Inductive ex {A : Type} (P : A -> Prop) : Prop :=
  | ex_intro : forall x : A, P x -> ex P.

Notation "'exists' x , p" :=
  (ex (fun x => p))
    (at level 200, right associativity) : type_scope.

End Ex.

(** 这里恐怕需要稍作展开。
    核心定义针对一个类型构造子 [ex]，它可用于构造形如 [ex P] 的命题，
    其中 [P] 本身是从类型 [A] 中的见证值到命题的【函数】。
    构造子 [ex_intro] 则给出了一种方式：给定见证 [x] 和 [P x] 的证明，
    便可构造 [ex P] 的证据。

    标准库中的记号是对上述定义的轻微扩展，
    使 [exists x y, P x y] 之类的语法形式成为可能。 *)

(** 我们更熟悉的形式 [exists x, ev x] 会脱糖为涉及 [ex] 的表达式： *)

Check ex (fun n => ev n) : Prop.

(** 下面是如何定义涉及 [ex] 的显式证明对象： *)

Definition some_nat_is_even : exists n, ev n :=
  ex_intro ev 4 (ev_SS 2 (ev_SS 0 ev_0)).

(** **** 练习： 2 stars，标准 (ex_ev_Sn)

    为下列命题构造一个证明对象。 *)

Definition ex_ev_Sn : ex (fun n => ev (S n))
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** 要在证明项中解构存在量词，我们只需使用 match： *)
Definition dist_exists_or_term (X:Type) (P Q : X -> Prop) :
  (exists x, P x \/ Q x) -> (exists x, P x) \/ (exists x, Q x) :=
  fun H => match H with
           | ex_intro _ x Hx =>
               match Hx with
               | or_introl HPx => or_introl (ex_intro _ x HPx)
               | or_intror HQx => or_intror (ex_intro _ x HQx)
               end
           end.

(** **** 练习： 2 stars，标准 (ex_match)

    为下列命题构造一个证明对象： *)
Definition ex_match : forall (A : Type) (P Q : A -> Prop),
  (forall x, P x -> Q x) ->
  (exists x, P x) -> (exists x, Q x)
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(* ================================================================= *)
(** ** [True] 与 [False] *)

(** [True] 命题的归纳定义很简单： *)

Inductive True : Prop :=
  | I : True.

(** 它有一个构造子（因此 [True] 的每个证明都相同，
    所以给出一个 [True] 的证明并不提供信息。） *)

(** **** 练习： 1 star，标准 (p_implies_true)

    为下列命题构造一个证明对象。 *)

Definition p_implies_true : forall P, P -> True
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** [False] 同样简单，简单到第一眼看上去可能像语法错误！ *)

Inductive False : Prop := .

(** [False] 是一个【没有】构造子的归纳类型，也就是说，无法为它
    构造任何证据。例如，没有办法补全如下定义使之成功。 *)

Fail
  Definition contra : False :=
  42.

(** 但可以通过模式匹配来解构 [False]：它没有构造子，因此不可能
    有与之匹配的模式。所以这个模式匹配同样简单得一眼看上去
    像是语法错误。 *)

Definition false_implies_zero_eq_one : False -> 0 = 1 :=
  fun contra => match contra with end.

(** 由于没有分支需要求值，[match] 表达式可以被认为具有我们想要的
    任何类型，包括 [0 = 1]。幸运的是，我们永远无法让该 [match]
    求值，因为根本构造不出类型为 [False] 的值传给它。 *)

(** **** 练习： 1 star，标准 (ex_falso_quodlibet')

    为下列命题构造一个证明对象。 *)

Definition ex_falso_quodlibet' : forall P, False -> P
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

End Props.

(* ################################################################# *)
(** * 相等关系 *)

(** 连 Rocq 的相等关系都不是内置的。我们可以自己定义它： *)

Module EqualityPlayground.

Inductive eq {X:Type} : X -> X -> Prop :=
  | eq_refl : forall x, eq x x.

Notation "x == y" := (eq x y)
                       (at level 70, no associativity)
                     : type_scope.

(** 理解这一定义（它只是标准库定义的轻微变体）的方式是：
    给定集合 [X]，它定义了一个命题【族|Family】，以 [X] 中的
    值对（[x] 与 [y]）为索引，即「[x] 等于 [y]」。
    构造该族中成员的证据只有一种方式：
    把构造子 [eq_refl] 应用于类型 [X] 和单个值 [x : X]，
    产生 [x] 等于 [x] 的证据。

    因此，其他形如 [eq x y] 而 [x] 与 [y] 并不相同的类型
    都没有居留项。 *)

(** 可以用 [eq_refl] 构造证据，例如 [2 = 2] 的证据。
    也能用它构造 [1 + 1 = 2] 的证据吗？可以。那就是同一份证据！

    原因是 Rocq 把按一组简单计算规则【可转换|Convertible】的任何
    两个项视为「相同」。

    这些规则与 [Compute] 所用的规则相似，包括函数应用的求值、
    定义的内联以及 [match] 的化简。  *)

Lemma four: 2 + 2 == 1 + 3.
Proof.
  apply eq_refl.
Qed.

(** 迄今为止用来证明相等的 [reflexivity] 策略，本质上只是
    [apply eq_refl] 的简写。

    在基于策略的相等证明中，转换规则通常隐藏在 [simpl] 的使用里，
    不论那是显式调用，还是隐含于 [reflexivity] 之类的其他策略中。

    但在下面的显式证明对象中，可以直接看到它们在起作用： *)

Definition four' : 2 + 2 == 1 + 3 :=
  eq_refl 4.

Definition singleton : forall (X:Type) (x:X), []++[x] == x::[]  :=
  fun (X:Type) (x:X) => eq_refl [x].

(** 我们也可以对相等证明做模式匹配： *)
Definition eq_add : forall (n1 n2 : nat), n1 == n2 -> (S n1) == (S n2) :=
  fun n1 n2 Heq =>
    match Heq with
    | eq_refl n => eq_refl (S n)
    end.

(** 对 [n1 == n2] 做模式匹配会得到一个项 [n]，它在我们
    需要产出的类型中替换了 [n1] 和 [n2]，于是要产出的东西就从
    [(S n1) == (S n2)] 变成了 [(S n) == (S n)]，
    我们用 [eq_refl (S n)] 来建立它。 *)

(** 若尝试使用通常的策略工具箱（如 [rewrite] 和 [reflexivity]），
    基于策略的证明会遇到一些困难。
    那些策略适用于 Rocq 所知的【广集|Setoid】关系（如 [=]），
    但不适用于我们的 [==]。
    可以向 Rocq 证明 [==] 是广集，但更简单的方式是改用
    [destruct] 和 [apply]。 *)

Theorem eq_add' : forall (n1 n2 : nat), n1 == n2 -> (S n1) == (S n2).
Proof.
  intros n1 n2 Heq.
  Fail rewrite Heq. (* doesn't work for _our_ == relation *)
  destruct Heq as [n]. (* n1 and n2 replaced by n in the goal! *)
  Fail reflexivity. (* doesn't work for _our_ == relation *)
  apply eq_refl.
Qed.

(** **** 练习： 2 stars，标准 (eq_cons)

    为下列定理构造证明对象。对相等假设使用模式匹配。 *)

Definition eq_cons : forall (X : Type) (h1 h2 : X) (t1 t2 : list X),
    h1 == h2 -> t1 == t2 -> h1 :: t1 == h2 :: t2
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (equality__leibniz_equality)

    相等的归纳定义蕴含【莱布尼茨相等|Leibniz Equality】：
    当我们说「[x] 与 [y] 相等」时，
    意思是 [x] 所满足的每个性质 [P] 也为 [y] 所满足。证明这一点。 *)

Lemma equality__leibniz_equality : forall (X : Type) (x y: X),
  x == y -> forall (P : X -> Prop), P x -> P y.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (equality__leibniz_equality_term)

    为上一练习构造证明对象。它只需要匿名函数和模式匹配；上一练习
    中由策略构造的大型证明项不必要地复杂。提示：尽快做模式匹配。 *)
Definition equality__leibniz_equality_term : forall (X : Type) (x y: X),
    x == y -> forall P : (X -> Prop), P x -> P y
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (leibniz_equality__equality)

    表明事实上相等的归纳定义与莱布尼茨相等【等价】。提示：证明相当
    短；你大约只需发明一个巧妙的性质 [P] 来实例化前件。*)

Lemma leibniz_equality__equality : forall (X : Type) (x y: X),
  (forall P:X->Prop, P x -> P y) -> x == y.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

End EqualityPlayground.

(* ================================================================= *)
(** ** 再论反演 *)

(** 我们见过 [inversion] 既用于相等假设，
    也用于关于归纳定义命题的假设。
    既然已看到这些实际上是同一回事，现在可以更仔细地考察 [inversion]
    的行为。

    一般来说，[inversion] 策略……

    - 接受一个假设 [H]，其类型 [P] 由归纳定义，并且

    - 对 [P] 定义中的每个构造子 [C]，

      - 生成一个新子目标，其中我们假设 [H] 是用 [C] 构造的，

      - 把 [C] 的实参（前提）作为额外假设加入子目标的语境，

      - 把 [C] 的结论（结果类型）与当前目标匹配，
        并计算出为使 [C] 可应用所必须成立的一组等式，

      - 把这些等式加入语境（并为方便起见在目标中重写它们），以及

      - 若这些等式不可满足（例如涉及 [S n = O] 之类），
        立即解决该子目标。 *)

(** 【示例】：若反演一个用 [or] 构造的假设，由于 [or] 有两个构造子，
    会生成两个子目标。构造子的结论（结果类型，即 [P \/ Q]）对 [P]
    或 [Q] 的形式不加任何限制，所以子目标语境中不会多出等式。 *)

(** 【示例】：若反演一个用 [and] 构造的假设，由于它只有一个构造子，
    只会生成一个子目标。同样，构造子的结论（结果类型，即 [P /\ Q]）
    对 [P] 或 [Q] 的形式不加任何限制，所以子目标语境中不会多出
    等式。不过该构造子确实有两个实参，它们在子目标的语境中可以
    看到。 *)

(** 【示例】：若反演一个用 [eq] 构造的假设，同样只有一个构造子，
    因此只生成一个子目标。但这一次，[eq_refl] 构造子的形式确实
    给了我们额外信息：它告诉我们 [eq] 的两个实参必须相同！
    [inversion] 策略会把这一事实加入语境。 *)

(* ################################################################# *)
(** * Rocq 的可信计算基 *)

(** 任何自动证明助手都会引出一个问题：「我们为什么应该
    信任它？」换言之，若实现中存在 bug，使其全部推理都变得可疑，
    那该如何是好？

    完全消除这种担忧是不可能的，但 Rocq 基于柯里-霍华德对应
    这一事实给了它坚实基础。
    因为命题只是类型、证明只是项，
    检查一个所谓命题的证明是否有效，就等于对该项做【类型检查|Type Checking】。
    类型检查器是相对小而直接的程序。
    所以 Rocq 的【可信计算基|Trusted Computing Base】，即我们必须
    相信其正确运行的那部分代码，也很小。

    类型检查器必须做什么？其首要工作是确保每次函数应用中，
    期望的实参类型与实际实参类型相匹配；确保 [match] 表达式的
    各分支都是属于被匹配归纳类型的构造子模式；确保 [match] 的
    所有分支返回同一类型；如此等等。 *)

(** 还有几处额外的细节：

    首先，由于 Rocq 的类型本身可以是表达式，
    检查器必须先（用计算规则）把它们规范化再比较。

    其次，检查器必须确保 [match] 表达式是【穷尽的】，
    即对每个可能的构造子都必须有一个分支。
    为看清原因，考虑如下所谓的证明对象： *)

Fail Definition or_bogus : forall P Q, P \/ Q -> P :=
  fun (P Q : Prop) (A : P \/ Q) =>
    match A with
    | or_introl H => H
    end.

(** 这里所有类型都正确匹配，但 [match] 只考虑了 [or] 的可能
    构造子之一。Rocq 的穷尽性检查会拒绝该定义。

    第三，检查器必须确保每个递归函数终止。
    它用语法检查确保每次递归调用都作用于原实参的子表达式。
    为看清这为何至关重要，考虑如下所谓的证明： *)

Fail Fixpoint infinite_loop {X : Type} (n : nat) {struct n} : X :=
  infinite_loop n.

Fail Definition falso : False := infinite_loop 0.

(** 递归函数 [infinite_loop] 声称可返回你想要的任何类型 [X]
    的值。（函数上的 [struct] 注解告诉 Rocq 它对实参 [n] 而非 [X]
    递归。）若 Rocq 允许 [infinite_loop]，则 [falso] 将可定义，
    从而给出 [False] 的证据。所以 Rocq 拒绝 [infinite_loop]。 *)

(** 注意 Rocq 的可靠性只依赖于该类型检查引擎的正确性，而不
    依赖策略机制。若策略实现中有 bug（偶尔确实会发生），该策略
    可能构造无效的证明项。但当你键入 [Qed] 时，Rocq 从头检查该项
    是否有效。只有证明通过类型检查器的定理才能用于进一步的证明
    开发。  *)

(* ################################################################# *)
(** * 更多练习 *)

(** 下列大多数定理已在 [Logic] 中用策略证明过。现在直接为它们
    构造证明对象。 *)

(** **** 练习： 2 stars，标准 (and_assoc) *)
Definition and_assoc : forall P Q R : Prop,
    P /\ (Q /\ R) -> (P /\ Q) /\ R
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (or_distributes_over_and) *)
Definition or_distributes_over_and : forall P Q R : Prop,
    P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R)
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (negations) *)
Definition double_neg : forall P : Prop,
    P -> ~~P
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition contradiction_implies_anything : forall P Q : Prop,
    (P /\ ~P) -> Q
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition de_morgan_not_or : forall P Q : Prop,
    ~ (P \/ Q) -> ~P /\ ~Q
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (currying) *)
Definition curry : forall P Q R : Prop,
    ((P /\ Q) -> R) -> (P -> (Q -> R))
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Definition uncurry : forall P Q R : Prop,
    (P -> (Q -> R)) -> ((P /\ Q) -> R)
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.
(** [] *)

(* ################################################################# *)
(** * 证明无关性（高级） *)

(** 在 [Logic] 中我们见过函数外延性可以加入 Rocq。关于命题的
    类似概念也可以定义（若需要还可作为公理加入）： *)

Definition propositional_extensionality : Prop :=
  forall (P Q : Prop), (P <-> Q) -> P = Q.

(** 【命题外延性|Propositional Extensionality】断言：若两个命题
    等价，即互相蕴含，则它们事实上相等。这两个命题的【证明对象】
    可能是语法上不同的项，但命题外延性忽视这一点，正如函数外延性
    忽视函数之间的语法差异。 *)

(** **** 练习： 1 star，高级 (pe_implies_or_eq)

    证明命题外延性的如下推论。 *)

Theorem pe_implies_or_eq :
  propositional_extensionality ->
  forall (P Q : Prop), (P \/ Q) = (Q \/ P).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，高级 (pe_implies_true_eq)

    证明：作为命题外延性的推论，若命题 [P] 可证，则它等于 [True]。 *)

Lemma pe_implies_true_eq :
  propositional_extensionality ->
  forall (P : Prop), P -> True = P.
Proof. (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (pe_implies_pi)

    （致谢：该定理及其证明技术受 Gert Smolka 手稿 Modeling and
    Proving in Computational Type Theory Using the Coq Proof
    Assistant, 2021 启发。 *)

(** 命题外延性另一个或许令人惊讶的推论是它蕴含【证明无关性|Proof Irrelevance】，
    后者断言一个命题的所有证明对象都相等。*)

Definition proof_irrelevance : Prop :=
  forall (P : Prop) (pf1 pf2 : P), pf1 = pf2.

(** 证明该事实。用 [pe_implies_true_eq] 确立 [proof_irrelevance]
    中的命题 [P] 等于 [True]。利用该等式确立两个证明对象 [pf1]
    和 [pf2] 都必须就是 [I]。 *)

Theorem pe_implies_pi :
  propositional_extensionality -> proof_irrelevance.
Proof. (* 在这里填写 *) Admitted.
(** [] *)

(* 2026-12-03 20:26 *)
