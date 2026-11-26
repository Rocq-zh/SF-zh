(** * HoareAsLogic: 作为一种逻辑的霍尔逻辑 *)

(** [Hoare] 一章对【霍尔逻辑|Hoare Logic】的介绍是
    【模型论|Model Theory】式的。每个构造子的证明规则，都是关于
    程序求值行为的【定理】。程序正确性（【霍尔三元组|Hoare Triple】
    的成立）的证明，就是在 Rocq 中直接组合这些定理。

    还有另一种介绍方式：定义一个完全独立的证明系统。
    这是一套谈论命令、霍尔三元组等内容的公理与
    【推理规则|Inference Rule】。我们宣称，霍尔三元组的一个证明
    是【那个】逻辑中的一个【合法导出式|Valid Derivation】。
    为此，只需对该新逻辑中的【合法导出式】给出归纳定义。

    本章是可选的。阅读它之前，你需要先阅读【《逻辑基础》】
    （【《软件基础》】第一卷）中的 [ProofObjects] 一章。 *)

Set Warnings "-deprecated-hint-without-locality,-deprecated-hint-without-locality,-parsing".
From PLF Require Import Maps.
From PLF Require Import Hoare.

Hint Constructors ceval : core.

(* ################################################################# *)
(** * 霍尔逻辑与模型论 *)

(** 在 [Hoare] 中，我们引入了包含前置条件、命令和
    后置条件的霍尔三元组。例如（这里特意避开我们先前引入的记法），

      Pre:  X = 0
      Com:  X := X + 1
      Post: X = 1

    是一个霍尔三元组，下面这个也是：

      Pre:  X = 0
      Com:  skip
      Post: X = 1

    两者有一个重要区别。前者表达了关于 Imp 程序如何执行的事实；
    后者没有。

    为了刻画这一区别，我们引入定义 [valid_hoare_triple]。
    它描述三元组何时表达这样的事实。我们重复该定义，
    但这次称之为 [valid]： *)

Definition valid (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  forall st st',
     st =[ c ]=> st'  ->
     P st  ->
     Q st'.

(** 这种【成立】概念基于 Imp 程序如何执行的底层模型。
    该模型本身基于状态。因此，

      Pre:  X = 0
      Com:  X := X + 1
      Post: X = 1

    是【成立】的，因为从任何 [X] 为 [0] 的状态出发执行 [X := X + 1]，
    我们都保证到达一个 [X] 为 [1] 的状态。但是，

      Pre:  X = 0
      Com:  skip
      Post: X = 1

    是【不成立】的，因为从任何 [X] 为 [0] 的状态出发，
    我们都保证不会改变状态，所以 [X] 不可能是 [1]。 *)

(** 到目前为止，我们在霍尔三元组的语法（写作 [{{P}} c {{Q}}]）
    与它的成立性（由 [valid] 表达）之间做了双关。本质上，我们说
    该语法的语义含义就是 [valid] 返回的命题。这种赋予语法对象
    语义含义的方式，属于数学逻辑中称为【模型论】的分支。 *)

(** 我们通过模型论研究霍尔逻辑。这条路径引导我们：
    用同一套基于状态的模型陈述证明规则，并在其中证明程序正确性。
    不过还有另一种方式。它在霍尔逻辑中可以说更为常见。
    接下来我们转向它。 *)

(* ################################################################# *)
(** * 霍尔逻辑与证明论 *)

(** 不用状态和求值作为推理的基础，我们转而以 [Hoare]
    中的证明规则为基础。那些证明规则给出了一组公理与推理规则，
    它们本身就构成一种逻辑。我们在此重述如下： *)

(**

             ----------------  (hoare_skip)
             {{P}} skip {{P}}

             ----------------------------- (hoare_asgn)
             {{Q [X |-> a]}} X := a {{Q}}

               {{P}} c1 {{Q}}
               {{Q}} c2 {{R}}
              ------------------  (hoare_seq)
              {{P}} c1; c2 {{R}}

              {{P /\   b}} c1 {{Q}}
              {{P /\ ~ b}} c2 {{Q}}
      ------------------------------------  (hoare_if)
      {{P}} if b then c1 else c2 end {{Q}}

            {{P /\ b}} c {{P}}
      ----------------------------- (hoare_while)
      {{P} while b do c end {{P /\ ~b}}

                {{P'}} c {{Q'}}
                   P ->> P'
                   Q' ->> Q
         -----------------------------   (hoare_consequence)
                {{P}} c {{Q}}
*)

(** 把那些规则中的霍尔三元组，读作除了规则所赋予的含义之外
    别无意义的东西。忘掉状态和求值吧。它们只是语法；
    规则告诉我们如何以合法的方式操纵它们。

    透过这个新视角，三元组 [{{X = 0}} X := X + 1 {{X = 1}}]
    是【可导出】的，因为我们可以用这些规则构造出一棵证明树： *)

(**

                    ---------------------------  (hoare_asgn)
   X=0 ->> X+1=1    {{X+1=1}} X := X+1 {{X=1}}
   -------------------------------------------------------  (hoare_consequence)
                     {{X=0}} X := X+1 {{X=1}}
*)

(** 每一步要么用了一条规则，要么诉诸关于【断言|Assertion】
    的推理。后者不涉及霍尔三元组。（注意我们略去了上面
    [hoare_consequence] 的平凡部分，即 X=1 ->> X=1。这纯粹是
    因为横向空间限制：一行塞不下那么多字符，页面又得保持可读。
    如果你愿意，可以把它想成改用了 [hoare_consequence_pre]。）

    另一方面，[{{X = 0}} skip {{X = 1}}] 【不可】导出，
    因为没有任何办法应用这些规则，构造出以该三元组为根的
    证明树。 *)

(** 这种方式不基于模型。它基于三元组如何用于构造证明树，
    由此赋予三元组含义。这是赋予语法对象语义含义的另一种方式，
    属于数学逻辑中称为【证明论|Proof Theory】的分支。

    本章余下部分的目标：用证明论形式化霍尔逻辑，
    然后证明模型论与证明论两种形式化彼此一致。 *)

(* ################################################################# *)
(** * 可导出性 *)

(** 为了形式化霍尔三元组的【可导出性|Derivability】，我们引入
    归纳类型 [derivable]，它描述用霍尔规则构成的合法证明树。 *)

Inductive derivable : Assertion -> com -> Assertion -> Type :=
  | H_Skip : forall P,
      derivable P <{skip}> P
  | H_Asgn : forall Q V a,
      derivable ({{Q [V |-> a]}}) <{V := a}> Q
  | H_Seq : forall P c Q d R,
      derivable Q d R -> derivable P c Q -> derivable P <{c;d}> R
  | H_If : forall P Q b c1 c2,
    derivable (fun st => P st /\ bassertion b st) c1 Q ->
    derivable (fun st => P st /\ ~(bassertion b st)) c2 Q ->
    derivable P <{if b then c1 else c2 end}> Q
  | H_While : forall P b c,
    derivable (fun st => P st /\ bassertion b st) c P ->
    derivable P <{while b do c end}> (fun st => P st /\ ~ (bassertion b st))
  | H_Consequence : forall (P Q P' Q' : Assertion) c,
    derivable P' c Q' ->
    (forall st, P st -> P' st) ->
    (forall st, Q' st -> Q st) ->
    derivable P c Q.

(** 我们不必包含对应 [hoare_consequence_pre] 或
    [hoare_consequence_post] 的公理，因为它们可以很容易地
    由 [H_Consequence] 证明。 *)

Lemma H_Consequence_pre : forall (P Q P': Assertion) c,
    derivable P' c Q ->
    (forall st, P st -> P' st) ->
    derivable P c Q.
Proof. eauto using H_Consequence. Qed.

Lemma H_Consequence_post  : forall (P Q Q' : Assertion) c,
    derivable P c Q' ->
    (forall st, Q' st -> Q st) ->
    derivable P c Q.
Proof. eauto using H_Consequence. Qed.

(** 作为示例，我们为如下三元组构造一棵证明树：

        {{(X=3) [X |-> X + 2] [X |-> X + 1]}}
      X := X + 1;
      X := X + 2
        {{X=3}}
*)
Example sample_proof :
  derivable
    ({{ $(fun st:state => st X = 3)  [X |-> X + 2] [X |-> X + 1] }})
    <{ X := X + 1; X := X + 2}>
    (fun st:state => st X = 3).
Proof.
  eapply H_Seq.
  - apply H_Asgn.
  - apply H_Asgn.
Qed.

(** 你可以看到证明脚本的结构如何反映证明树的结构：
    根部用的是序列规则；叶子处用的是赋值规则。 *)

(** **** Exercise: 3 stars, standard (provable_true_post) *)

(** 表明任何后置条件为 [True] 的霍尔三元组都是可导出的。
    对 [c] 施行归纳。 *)

Theorem provable_true_post : forall c P,
    derivable P c True.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, standard (provable_false_pre) *)

(** 表明任何前置条件为 [False] 的霍尔三元组都是可导出的。
    同样对 [c] 施行归纳。 *)

Theorem provable_false_pre : forall c Q,
    derivable False c Q.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)


(* ################################################################# *)
(** * 可靠性与完备性 *)

(** 我们现在有两种表述霍尔逻辑的方式：

    - 模型论方式用 [valid] 刻画霍尔三元组何时在一个基于状态的
      模型中成立。

    - 证明论方式用 [derivable] 刻画霍尔三元组何时作为证明树的
      末端是可导出的。

    这两种方式一致吗？成立的三元组恰好就是可导出的那些吗？
    这是数学逻辑中研究的一个标准问题。回答它有两个部分：

    - 一种逻辑是【可靠】的，如果一切可导出的都成立。

    - 一种逻辑是【完备】的，如果一切成立的都可导出。

    我们可以证明霍尔逻辑既可靠又完备。 *)

(** **** Exercise: 3 stars, standard (hoare_sound) *)

(** 证明若一个霍尔三元组是可导出的，则它是成立的。
    这项工作几乎都已在 [Hoare] 中作为定理 [hoare_skip]、
    [hoare_asgn] 等完成了；利用那些证明。对三元组的推导
    施行归纳。 *)

Theorem hoare_sound : forall P c Q,
  derivable P c Q -> valid P c Q.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 完备性的证明更具挑战性。为此，我们需要用一种名为
    【最弱前置条件|Weakest Precondition】的技术手段发明一些中间
    断言（[Hoare2] 中也讨论了它）。给定命令 [c] 和期望的
    后置条件 [Q]，最弱前置条件 [wp c Q] 是一个断言 [P]，
    满足两点。其一，[{{P}} c {{Q}}] 成立。其二，对任何其他
    断言 [P']，若 [{{P'}} c {{Q}}] 成立，则 [P' ->> P]。

    陈述这一想法的另一种方式是：[wp c Q] 就是如下断言： *)

Definition wp (c:com) (Q:Assertion) : Assertion :=
  fun s => forall s', s =[ c ]=> s' -> Q s'.

Hint Unfold wp : core.

(** 下面两个定理表明，关于 [wp] 的两种想法是一回事。 *)

Theorem wp_is_precondition : forall c Q,
  {{$(wp c Q)}} c {{Q}}.
Proof. auto. Qed.

Theorem wp_is_weakest : forall c Q P',
    {{P'}} c {{Q}} ->
    P' ->> (wp c Q).
Proof. eauto. Qed.

(** 最弱前置条件很有用。它让我们能识别出否则需要巧妙心思
    才能得到的断言。接下来的两个引理展示了这一点。 *)

(** **** Exercise: 1 star, standard (wp_seq) *)

(** 如果我们有一个序列 [c1; c2]，却没有 [c1] 与 [c2] 之间
    应当成立什么的中间断言，怎么办？没问题。证明 [wp c2 Q]
    足以充当这样的断言。 *)

Lemma wp_seq : forall P Q c1 c2,
    derivable P c1 (wp c2 Q) -> derivable (wp c2 Q) c2 Q -> derivable P <{c1; c2}> Q.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 2 stars, standard (wp_invariant) *)

(** 如果我们有一个 while 循环，却没有它的不变式，怎么办？
    没问题。证明对任意 [Q]，断言 [wp (while b do c end) Q]
    是 [while b do c end] 的一个循环不变式。 *)

Lemma wp_invariant : forall b c Q,
    valid ({{$(wp <{while b do c end}> Q) /\ b}}) c (wp <{while b do c end}> Q).
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 4 stars, standard (hoare_complete) *)

(** 现在我们准备好证明霍尔逻辑的完备性了。完成下面定理的证明。

    提示：[while] 分支使用 [wp_invariant] 建议的不变式。

    致谢：我们对这一证明的思路受以下资料启发：

      {https://www.ps.uni-saarland.de/courses/sem-ws11/script/Hoare.html}
*)

Theorem hoare_complete: forall P c Q,
  valid P c Q -> derivable P c Q.
Proof.
  unfold valid. intros P c. generalize dependent P.
  induction c; intros P Q HT.
  (* FILL IN HERE *) Admitted.

(** [] *)


(* ################################################################# *)
(** * 后记：可判定性 *)

(** 我们或许希望霍尔逻辑是【可判定】的。也就是说，存在一个
    （会终止的）算法，即一个【判定过程|Decision Procedure】，
    能判定给定的霍尔三元组是否成立或可导出。遗憾的是，
    这样的判定过程不可能存在。

    考虑三元组 [{{True}} c {{False}}]。它成立当且仅当 [c]
    不终止。因此，任何能判定任意三元组成立性的算法
    都能解决停机问题。

    类似地，三元组 [{{True}} skip {{P}}] 成立当且仅当
    [forall s, P s] 成立，其中 [P] 是 Rocq 逻辑中的任意断言。
    但这个逻辑强大到远非可判定的。 *)

(* 2026-11-26 15:07 *)
