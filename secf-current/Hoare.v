(** * Hoare: 霍尔逻辑，第一部分 *)

Set Warnings "-notation-overridden".
From SECF Require Import Maps.
From Stdlib Require Import Bool.
From Stdlib Require Import Arith.
From Stdlib Require Import EqNat.
From Stdlib Require Import PeanoNat. Import Nat.
From Stdlib Require Import Lia.
From SECF Require Export Imp.

(** 在【《逻辑基础》】（【《软件基础》】第一卷）的最后一章中，
    我们开始运用课程第一部分建立的数学工具，
    研究一个小型编程语言 Imp 的理论。

    - 我们为 Imp 定义了一种【抽象语法树|Abstract Syntax Tree】类型，
      以及一个【求值关系|Evaluation Relation】（状态上的偏函数），
      它刻画了程序的【操作语义|Operational Semantics】。

      我们定义的语言虽然很小，却捕捉到了 C、C++、Java 等成熟语言的
      关键特性，包括可变状态这一基本概念以及若干常见控制结构。

    - 我们证明了许多【元理论性质|Metatheoretic Property】；
      所谓「元」，是指这些性质针对整个语言，
      而非其中的特定程序。这些性质包括：

        - 求值的【确定性|Determinism】

        - 用不同方式写出的定义之间的【等价|Equivalence】
          （例如，算术表达式求值的函数式定义与关系式定义）

        - 特定类别程序的【停机|Termination】保证

        - 若干有用程序变换的正确性（即保持程序含义）

        - 程序的【行为等价|Behavioral Equivalence】
          （在 [Equiv] 一章中）。 *)

(** 即便到此为止，我们也已经收获颇丰：
    一套在数学上精确、灵活且易用的工具，可用于定义和讨论编程语言及其特性，
    并已用于确立一组关键性质。
    语言设计者、编译器作者和用户都可能关心这些性质。
    其中许多性质对理解编程语言如此基础，
    以至于我们可能不会自觉地把它们当作「定理」。
    但直观上显然的性质有时可能相当微妙
    （有时还会微妙地出错！）。

    在本卷稍后讨论【类型|Type】与【类型可靠性|Type Soundness】时，
    我们会回到语言整体的元理论性质这一主题。
    不过在本章中，我们转向另一组问题。
*)
(** 本章的目标是开发一套工具，完成若干简单的
    【程序验证|Program Verification】示例，
    即利用 Imp 的精确定义，形式化地证明特定程序满足
    关于其行为的特定【规约|Specification】。

    我们将构建一个称为【Floyd-Hoare 逻辑|Floyd-Hoare Logic】的推理系统，
    通常简称为【霍尔逻辑|Hoare Logic】。
    Imp 的每个语法构造都配有一条通用的「证明规则」，
    可用来组合式地推理含该构造程序的正确性。 *)

(** 霍尔逻辑起源于 1960 年代，至今仍是深入研究的主题。
    它是学术界与工业界众多工具的核心，
    用于规约和验证真实软件系统。 *)

(** 霍尔逻辑结合了两个精妙的想法：
    一种自然书写程序规约的方式，
    以及一种【结构化证明技术|Structured Proof Technique】，
    用于证明程序满足此类规约。
    这里的「结构化」是指证明的结构直接反映程序的结构。 *)

(* ################################################################# *)
(** * 断言 *)

(** 【断言|Assertion】是关于程序内存状态的逻辑论断，
    形式化地说，就是 [state] 的一个【性质|Property】。 *)

Definition Assertion := state -> Prop.

(** 例如，

    - [fun st => st X = 3] 对 [X] 的值为 [3] 的状态 [st] 成立，

    - [fun st => True] 对所有状态成立，而

    - [fun st => False] 对任何状态都不成立。 *)

(** **** 练习： 1 star，标准，可选 (assertions)

    用中文（或你最喜欢的自然语言）重新表述下列断言。 *)

Module ExAssertions.
Definition assertion1 : Assertion := fun st => st X <= st Y.
Definition assertion2 : Assertion :=
  fun st => st X = 3 \/ st X <= st Y.
Definition assertion3 : Assertion :=
  fun st => st Z * st Z <= st X /\
            ~ (((S (st Z)) * (S (st Z))) <= st X).
Definition assertion4 : Assertion :=
  fun st => st Z = max (st X) (st Y).
(* 在这里填写 *)
End ExAssertions.
(** [] *)

(* ================================================================= *)
(** ** 断言的记号 *)

(** 这种写下断言的方式可能有点繁琐，原因有二：
    (1) 我们写的每个断言都将以 [fun st => ] 开头；
    (2) 这个状态 [st] 是我们唯一用来在断言中查找变量的状态
    （我们几乎不需要同时谈论两个不同的内存状态）。
    为了非形式化地讨论示例，我们会采用一些简化约定：
    省略开头的 [fun st =>]，并直接写 [X] 来表示 [st X]。
    因此，我们可以不写

      fun st => st X = m

    而简写为

      {{ X = m }}.
*)

(** 这里的「双花括号」[{{] 和 [}}] 划定了一个断言的范围。
    下面会看到更多示例。 *)

(** 这个示例也说明了我们在霍尔逻辑各章中始终采用的一个约定。
    在非形式化的断言中，[X]、[Y]、[Z] 这样的大写字母是 Imp 变量，
    而 [x]、[y]、[m]、[n] 这样的小写字母是普通的 Rocq 变量
    （类型为 [nat]）。因此从非形式化翻译到形式化时，
    我们把 [X] 换成 [st X]，而 [m] 保持不变。

    借助强制转换和记号作用域，我们可以在 Rocq 中用一点语法技巧
    实现上述约定，就像在 [Imp] 中使用 [<{ com }>] 记号那样。
    当这个新记号出现在 [{{ _ }}] 作用域中，
    或 Rocq 知道表达式类型为 [Assertion] 时，
    它会自动把 [aexp]、数字和 [Prop] 提升为 [Assertion]。

    无需理解这些记号技巧的细节。我们在讲义的 HTML 版本中
    把它们隐藏了起来。（我们自己也只理解其中一部分！）
    有关细节请参见 Rocq 源码。 *)

Definition Aexp : Type := state -> nat.

Definition assert_of_Prop (P : Prop) : Assertion := fun _ => P.
Definition Aexp_of_nat (n : nat) : Aexp := fun _ => n.

Definition Aexp_of_aexp (a : aexp) : Aexp := fun st => aeval st a.

Coercion assert_of_Prop : Sortclass >-> Assertion.
Coercion Aexp_of_nat : nat >-> Aexp.
Coercion Aexp_of_aexp : aexp >-> Aexp.

Arguments assert_of_Prop /.
Arguments Aexp_of_nat /.
Arguments Aexp_of_aexp /.

Declare Custom Entry assn. (* The grammar for Hoare logic Assertions *)
Declare Scope assertion_scope.
Bind Scope assertion_scope with Assertion.
Bind Scope assertion_scope with Aexp.
Delimit Scope assertion_scope with assertion.

(** 这种方法有一个小局限：我们无法自动将断言中的函数应用
    强制转换为正确传入状态的形式，当实参应解释为 Imp 算术表达式时
    尤其如此。因此，我们引入记号 [#f e1 .. en]，它表示
    [(fun st => f (e1 st) .. (en st))]。
    需要时，我们可以手动将此类函数调用标记为断言的一部分。 *)

Notation "# f x .. y" := (fun st => (.. (f ((x:Aexp) st)) .. ((y:Aexp) st)))
                  (in custom assn at level 2,
                  f constr at level 0, x custom assn at level 1,
                  y custom assn at level 1) : assertion_scope.

Notation "P -> Q" := (fun st => (P:Assertion) st -> (Q:Assertion) st) (in custom assn at level 99, right associativity) : assertion_scope.
Notation "P <-> Q" := (fun st => (P:Assertion) st <-> (Q:Assertion) st) (in custom assn at level 95) : assertion_scope.

Notation "P \/ Q" := (fun st => (P:Assertion) st \/ (Q:Assertion) st) (in custom assn at level 85, right associativity) : assertion_scope.
Notation "P /\ Q" := (fun st => (P:Assertion) st /\ (Q:Assertion) st) (in custom assn at level 80, right associativity) : assertion_scope.
Notation "~ P" := (fun st => ~ ((P:Assertion) st)) (in custom assn at level 75, right associativity) : assertion_scope.
Notation "a = b" := (fun st => (a:Aexp) st = (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a <> b" := (fun st => (a:Aexp) st <> (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a <= b" := (fun st => (a:Aexp) st <= (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a < b" := (fun st => (a:Aexp) st < (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a >= b" := (fun st => (a:Aexp) st >= (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a > b" := (fun st => (a:Aexp) st > (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "'True'" := True.
Notation "'True'" := (fun st => True) (in custom assn at level 0) : assertion_scope.
Notation "'False'" := False.
Notation "'False'" := (fun st => False) (in custom assn at level 0) : assertion_scope.

Notation "a + b" := (fun st => (a:Aexp) st + (b:Aexp) st) (in custom assn at level 50, left associativity) : assertion_scope.
Notation "a - b" := (fun st => (a:Aexp) st - (b:Aexp) st) (in custom assn at level 50, left associativity) : assertion_scope.
Notation "a * b" := (fun st => (a:Aexp) st * (b:Aexp) st) (in custom assn at level 40, left associativity) : assertion_scope.

Notation "( x )" := x (in custom assn at level 0, x at level 99) : assertion_scope.

(** 有时我们需要「转义」一个原始的、由 Rocq 定义的函数，
    以表达特别复杂的断言。借助 [$] 前缀即可做到这一点，
    如 [{{ $(raw_rocq) }}]。

    例如，[{{ $(fun st => forall X, st X = 0) }}] 表示这样一个断言：
    给定状态中每个变量 [X] 都映射到 [0]。
 *)

Notation "$ f" := f (in custom assn at level 0, f constr at level 0) : assertion_scope.
Notation "x" := x (in custom assn at level 0, x constr at level 0) : assertion_scope.

Declare Scope hoare_spec_scope.
Open Scope hoare_spec_scope.

Notation "{{ e }}" := e (at level 2, e custom assn at level 99) : assertion_scope.
Open Scope assertion_scope.

(* ================================================================= *)
(** ** 断言的示例 *)

(** 下面是一些利用这个新记号的断言示例。 *)

Module  ExamplePrettyAssertions.
Definition assertion1 : Assertion := {{ X = 3 }}.
Definition assertion2 : Assertion := {{ True }}.
Definition assertion3 : Assertion := {{ False }}.
Definition assertion4 : Assertion := {{ True \/ False }}.
Definition assertion5 : Assertion := {{ X <= Y }}.
Definition assertion6 : Assertion := {{ X = 3 \/ X <= Y }}.
Definition assertion7 : Assertion := {{ Z = (#max X Y) }}.
Definition assertion8 : Assertion := {{ Z * Z <= X
                                        /\  ~ (((#S Z) * (#S Z)) <= X) }}.
Definition assertion9 : Assertion := {{ #add X Y > #max Y X }}.
End ExamplePrettyAssertions.

(* ================================================================= *)
(** ** 断言的蕴含 *)

(** 给定两个断言 [P] 和 [Q]，若每当 [P] 在某个状态 [st] 下成立时
    [Q] 也成立，则称 [P] 【蕴含】 [Q]，记作 [P ->> Q]。 *)

Definition assert_implies (P Q : Assertion) : Prop :=
  forall st, P st -> Q st.

(** 注意，【断言蕴含】 的记号类似于「通常的」Rocq 蕴含 [->]。 *)

Notation "P ->> Q" := (assert_implies P Q)
                        (at level 80) : hoare_spec_scope.

(** 我们还需要断言之间蕴含的「iff」变体： *)

Notation "P <<->> Q" := (P ->> Q /\ Q ->> P)
                          (at level 80) : hoare_spec_scope.

(** （这里的 [hoare_spec_scope] 注解告诉 Rocq，
    这个记号不是全局的，而是打算在特定语境中使用的。） *)

(* ################################################################# *)
(** * 霍尔三元组，非形式化 *)

(** 【霍尔三元组|Hoare Triple】是关于执行命令前后状态的一个论断。
    标准记号是

      {P} c {Q}

    意思是：

      - 若命令 [c] 从满足断言 [P] 的状态开始执行，
      - 且 [c] 最终在某个终止状态停机，
      - 则该终止状态满足断言 [Q]。

    断言 [P] 称为三元组的【前置条件|Precondition】，
    而 [Q] 是【后置条件|Postcondition】。

    由于单花括号在 Rocq 中已被用于其他用途，
    我们将用双花括号来写霍尔三元组：

       {{P}} c {{Q}}
*)
(** 例如，

    - 霍尔三元组

          {{X = 0}} X := X + 1 {{X = 1}}

      声明命令 [X := X + 1] 会把 [X = 0] 的状态
      变换为 [X = 1] 的状态。

    - 另一方面，

          forall m, {{X = m}} X := X + 1 {{X = m + 1}}

      是一个【命题】，它声明对任意 [m]，霍尔三元组 [{{X = m}} X :=
      X + 1 {{X = m + 1}}] 都成立。
      注意，两个断言中的 [m] 均指绑定在霍尔三元组之外的
      Rocq 变量 [m]。 *)

(** **** 练习： 1 star，标准，可选 (triples)

    用中文重新表述下列内容。

     1) {{True}} c {{X = 5}}

     2) forall m, {{X = m}} c {{X = m + 5)}}

     3) {{X <= Y}} c {{Y <= X}}

     4) {{True}} c {{False}}

     5) forall m,
          {{X = m}}
          c
          {{Y = real_fact m}}

     6) forall m,
          {{X = m}}
          c
          {{(Z * Z) <= m /\ ~ (((S Z) * (S Z)) <= m)}}
*)
(* 在这里填写

    [] *)

(** **** 练习： 1 star，标准，可选 (valid_triples)

    下列霍尔三元组哪些是【成立】的，亦即 [P]、[c]、[Q] 之间
    声明的关系为真？

   1) {{True}} X := 5 {{X = 5}}

   2) {{X = 2}} X := X + 1 {{X = 3}}

   3) {{True}} X := 5; Y := 0 {{X = 5}}

   4) {{X = 2 /\ X = 3}} X := 5 {{X = 0}}

   5) {{True}} skip {{False}}

   6) {{False}} skip {{True}}

   7) {{True}} while true do skip end {{False}}

   8) {{X = 0}}
        while X = 0 do X := X + 1 end
      {{X = 1}}

   9) {{X = 1}}
        while X <> 0 do X := X + 1 end
      {{X = 100}}
*)
(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 霍尔三元组，形式化 *)

(** 我们在 Rocq 中如下形式化成立的霍尔三元组： *)

Definition valid_hoare_triple
           (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  forall st st',
     st =[ c ]=> st' ->
     P st  ->
     Q st'.

(** 霍尔三元组的记号 *)

Notation "{{ P }} c {{ Q }}" :=
  (valid_hoare_triple P c Q)
    (at level 2, P custom assn at level 99, c custom com at level 99,
     Q custom assn at level 99)
    : hoare_spec_scope.

(** **** 练习： 1 star，标准 (hoare_post_true) *)

(** 证明：若 [Q] 在每个状态下都成立，
    则以 [Q] 为后置条件的任何三元组都成立。 *)

Theorem hoare_post_true : forall (P Q : Assertion) c,
  (forall st, Q st) ->
  {{P}} c {{Q}}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准，可选 (hoare_pre_false) *)

(** 证明：若 [P] 在任何状态下都不成立，
    则以 [P] 为前置条件的任何三元组都成立。 *)

Theorem hoare_pre_false : forall (P Q : Assertion) c,
  (forall st, ~ (P st)) ->
  {{P}} c {{Q}}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 证明规则 *)

(** 霍尔逻辑的目标是提供一种【组合式|Compositional】的方法，
    用来证明特定霍尔三元组的成立性。
    也就是说，程序正确性证明的结构应反映程序本身的结构。
    为此，在下面各节中，我们将为 Imp 中命令的不同语法形式
    各引入一条推理规则：赋值一条、顺序一条、条件一条，等等，
    外加几条将它们衔接起来的「结构」规则。
    然后我们就能用这些规则证明程序正确，
    而无需展开 [valid_hoare_triple] 的定义。 *)

(* ================================================================= *)
(** ** 跳过 *)

(** 由于 [skip] 不改变状态，它保持任何断言 [P]：

      --------------------  (hoare_skip)
      {{ P }} skip {{ P }}
*)

Theorem hoare_skip : forall P,
     {{P}} skip {{P}}.
Proof.
  intros P st st' H HP. inversion H; subst. assumption.
Qed.

(* ================================================================= *)
(** ** 顺序 *)

(** 假定命令 [c1] 将任意满足 [P] 的状态变为满足 [Q] 的状态，
    且命令 [c2] 将任意满足 [Q] 的状态变为满足 [R] 的状态。
    那么先执行 [c1] 再执行 [c2]，
    就会将任意满足 [P] 的状态变为满足 [R] 的状态：

        {{ P }} c1 {{ Q }}
        {{ Q }} c2 {{ R }}
       ----------------------  (hoare_seq)
       {{ P }} c1;c2 {{ R }}
*)

Theorem hoare_seq : forall P Q R c1 c2,
     {{Q}} c2 {{R}} ->
     {{P}} c1 {{Q}} ->
     {{P}} c1; c2 {{R}}.
Proof.
  intros P Q R c1 c2 H1 H2 st st' H12 Pre.
  inversion H12; subst.
  eauto.
Qed.

(** 注意，形式规则 [hoare_seq] 中前提的顺序是相反的
    （[c2] 在 [c1] 之前），这与常见使用场景中信息的自然流向一致。
    构造霍尔逻辑证明的自然方式是从程序末尾出发，
    从最终的后置条件逆着命令往回推，直到程序开头。 *)

(* ================================================================= *)
(** ** 赋值 *)

(** 赋值规则是霍尔逻辑中最基本的证明规则，
    其工作原理如下。

    考虑这个不完整的霍尔三元组：

       {{ ??? }}  X := Y  {{ X = 1 }}

    我们想把 [Y] 赋给 [X]，并在 [X] 为 [1] 的状态中结束。
    前置条件可能是什么？

    一种可能是 [Y = 1]：若 [Y] 已经是 [1]，
    则将其赋给 [X] 就会使 [X] 为 [1]。
    这导出一个成立的霍尔三元组：

       {{ Y = 1 }}  X := Y  {{ X = 1 }}

    想出这个前置条件似乎需要一点巧思，
    但其实有机械的方法可循：
    取后置条件 [X = 1]，
    在其中把 [X] 替换为 [Y]，
    也就是把赋值语句的左边替换为右边，
    于是得到前置条件 [Y = 1]。 *)

(** 同样的想法在更复杂的情形中也有效。
    例如：

       {{ ??? }}  X := X + Y  {{ X = 1 }}

    若把 [X = 1] 中的 [X] 替换为 [X + Y]，
    就得到 [X + Y = 1]。
    这再次导出一个成立的霍尔三元组：

       {{ X + Y = 1 }}  X := X + Y  {{ X = 1 }}

    为什么这个技巧有效？后置条件指出了我们希望
    被赋值的变量 [X] 满足的某个性质 [P]。
    在本例中，[P] 是「等于 [1]」。
    为了补全三元组并使其成立，
    我们需要指明一个保证该性质对 [X] 成立的前置条件。
    这样的前置条件必须确保同样的性质对【任何赋给】 [X] 的值都成立。
    所以在本例中，我们需要「等于 [1]」对 [X + Y] 成立，
    而这正是该技巧所保证的。 *)


(** 一般地，后置条件可以是某个任意断言 [Q]，
    赋值的右边可以是某个任意算术表达式 [a]：

       {{ ??? }}  X := a  {{ Q }}

    那么前置条件就是 [Q]，
    只是把其中 [X] 的任何出现替换为 [a]。

    我们为这种替换出现的想法引入一个记号：
    定义 [Q [X |-> a]] 表示「把 [a] 代入 [X] 的位置后的 [Q]」。

    这给出霍尔逻辑的赋值规则：

      {{ Q [X |-> a] }}  X := a  {{ Q }}

    阅读这条规则的一种方式如下：
    若希望 [X := a] 停机于满足 [Q] 的状态，
    则只需从一个满足 [Q]（但其中 [X] 的每处出现都代入了 [a]）的状态
    出发即可。 *)

(** 对许多人来说，这条规则起初看起来是「反向的」，
    因为它从后置条件走向前置条件。
    实际上，逆向推导很有道理：
    后置条件往往更为关键，因为它刻画了代码运行结束后
    成立的性质。

    不过，也可以表述一条「正向的」赋值规则。
    我们将在后面的一些练习中这样做。 *)

(** 下面是赋值规则的一些成立的实例：

      {{ (X <= 5) [X |-> X + 1] }}         (即 X + 1 <= 5)
        X := X + 1
      {{ X <= 5 }}

      {{ (X = 3) [X |-> 3] }}              (即 3 = 3)
        X := 3
      {{ X = 3 }}

      {{ (0 <= X /\ X <= 5) [X |-> 3] }}.  (即 0 <= 3 /\ 3 <= 5)
        X := 3
      {{ 0 <= X /\ X <= 5 }}
*)

(** 要形式化这条规则，我们必须先形式化「在断言中用表达式替换 Imp 变量」
    这一操作。我们称之为【断言替换|Assertion Substitution】，即 [assertion_sub]。

    直观地说，给定命题 [P]、变量 [X] 和算术表达式 [a]，
    我们想推导出另一个命题 [P']。
    它与 [P] 完全相同，只是 [P'] 应在 [P] 提及 [X] 之处提及 [a]。 *)

(** 这个操作与我们在 [Equiv] 中看到的
    用 Imp 表达式替换 Imp 变量的思路有关
    （即 [subst_aexp] 等函数）。不同之处在于，
    这里 [P] 是任意的 Rocq 断言，
    所以我们不能直接「编辑」它的文本。 *)

(** 不过，我们可以通过在一个更新后的状态中计算 [P]
    来达到同样的效果，该状态定义如下： *)

Definition assertion_sub X (a:aexp) (P:Assertion) : Assertion :=
  fun (st : state) => P (X !-> (aeval st a); st).

Notation "P [ X |-> a ]" := (assertion_sub X a P)
                              (in custom assn at level 10, left associativity,
                               P custom assn, X global, a custom com)
                          : assertion_scope.

(**  这个记号允许我们把这个操作写成：

        P[ X |-> a ]
*)

(** 也就是说，[P [X |-> a]] 表示一个断言 [P']。
    它的行为与 [P] 完全一样，只是每当 [P] 在当前状态中
    查找变量 [X] 时，[P'] 改用表达式 [a] 的值。 *)

(** 为了更细致地看清其运作方式，
    我们来计算几个示例。
    首先，假设 [P'] 是 [(X <= 5) [X |-> 3]]。
    更形式化地说，[P'] 是 Rocq 表达式

    fun st =>
      (fun st' => st' X <= 5)
      (X !-> aeval st 3 ; st),

    它简化为

    fun st =>
      (fun st' => st' X <= 5)
      (X !-> 3 ; st)

    并进一步简化为

    fun st =>
      ((X !-> 3 ; st) X) <= 5

    最终成为

    fun st =>
      3 <= 5.

    也就是说，[P'] 是断言 [3] 小于等于 [5]（正如预期）。 *)

(** 更有趣的示例，假设 [P'] 是 [(X <= 5) [X |->
    X + 1]]。形式化地说，[P'] 是 Rocq 表达式

    fun st =>
      (fun st' => st' X <= 5)
      (X !-> aeval st (X + 1); st),

    它简化为

    fun st =>
      (X !-> aeval st (X + 1) ; st) X <= 5

    并进一步简化为

    fun st =>
      (aeval st (X + 1)) <= 5.

    也就是说，[P'] 是断言 [X + 1] 至多为 [5]。
*)

(** 我们可以证明几个逻辑等价示例，
    形式化地表明这确实捕捉到了「断言替换」的直观含义： *)

Module ExampleAssertionSub.
Example equivalent_assertion1 :
  {{ (X <= 5) [X |-> 3] }} <<->> {{ 3 <= 5 }}.
Proof.
  split; unfold assert_implies, assertion_sub; intros st H;
  simpl in *; apply H.
Qed.

Example equivalent_assertion2 :
  {{ (X <= 5) [X |-> X + 1] }} <<->> {{ (X + 1) <= 5 }}.
Proof.
  split; unfold assert_implies, assertion_sub; intros st H;
  simpl in *; apply H.
Qed.
End ExampleAssertionSub.

(** 现在，利用我们刚定义的替换操作，
    可以给出赋值的精确证明规则：

      ---------------------------- (hoare_asgn)
      {{Q [X |-> a]}} X := a {{Q}}
*)

(** 我们可以形式化地证明这条规则确实成立。 *)

Theorem hoare_asgn : forall Q X (a:aexp),
  {{Q [X |-> a]}} X := a {{Q}}.
Proof.
  intros Q X a st st' HE HQ.
  inversion HE. subst.
  unfold assertion_sub in HQ. simpl in HQ. assumption.  Qed.

(** 下面是用这条规则给出的第一个霍尔三元组形式化证明。 *)

Example assertion_sub_example :
  {{(X < 5) [X |-> X + 1]}}
    X := X + 1
  {{X < 5}}.
Proof.
  apply hoare_asgn.  Qed.

(** 当然，我们可能更愿意使用这个更简单的三元组：

      {{X < 4}} X := X + 1 {{X < 5}}

   我们将在下一节看到如何做到这一点。 *)

(** 用 [exists] 提供一个合适的前置条件来补全这些霍尔三元组，
    然后用 [apply hoare_asgn] 证明它们。
    如果你发现该策略不够用，请仔细检查你是否正确补全了三元组。 *)

(** **** 练习： 2 stars，标准，可选 (hoare_asgn_examples1) *)
Example hoare_asgn_examples1 :
  exists P,
    {{ P }}
      X := 2 * X
    {{ X <= 10 }}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (hoare_asgn_examples2) *)
Example hoare_asgn_examples2 :
  exists P,
    {{ P }}
      X := 3
    {{ 0 <=  X /\ X <= 5 }}.
Proof. (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (hoare_asgn_wrong) *)

(** 几乎所有人第一次看到赋值规则时都觉得它是反向的。
    若你仍对此感到困惑，
    不妨思考几条备选的「正向」规则。
    下面是一个看起来很自然的规则：

      ------------------------------ (hoare_asgn_wrong)
      {{ True }} X := a {{ X = a }}

    给出一个反例表明这条规则是错误的，
    并用它来完成下面的证明，说明它确实是一个反例。
    （提示：这条规则对算术表达式 [a] 做了全称量化，
    所以你的反例需要给出一个使该规则不奏效的 [a]。） *)

Theorem hoare_asgn_wrong : exists a:aexp,
  ~ {{ True }} X := a {{ X = a }}.
Proof.
  (* 在这里填写 *) Admitted.
(* 在这里填写

    [] *)

(** **** 练习： 3 stars，高级，可选 (hoare_asgn_fwd)

    通过使用一个【参数|Parameter】[m]（一个 Rocq 数）来记住 [X] 的原值，
    我们可以定义一条赋值的霍尔规则，
    它直观地「正向工作」而非反向。

       ------------------------------------------ (hoare_asgn_fwd)
       {{fun st => P st /\ st X = m}}
         X := a
       {{fun st => P (X !-> m ; st) /\ st X = aeval (X !-> m ; st) a }}

    注意我们需要以「脱糖」形式写出后置条件，
    因为它需要谈论两个不同的状态：
    我们用 [X] 的原值来重建赋值发生前的状态 [st']。
    （还要注意这条规则比 [hoare_asgn] 更复杂！）

    证明这条规则是正确的。 *)

Theorem hoare_asgn_fwd :
  forall (m:nat) (a:aexp) (P : Assertion),
  {{P /\ X = m}}
    X := a
  {{ $(fun st => (P (X !-> m ; st)
             /\ st X = aeval (X !-> m ; st) a)) }}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，高级，可选 (hoare_asgn_fwd_exists)

    定义正向赋值规则的另一种方式，
    是对被赋值变量的原值做存在量化。证明它是正确的。

      ------------------------------------ (hoare_asgn_fwd_exists)
      {{fun st => P st}}
        X := a
      {{fun st => exists m, P (X !-> m ; st) /\
                     st X = aeval (X !-> m ; st) a }}
*)

Theorem hoare_asgn_fwd_exists :
  forall a (P : Assertion),
  {{ P }}
    X := a
  {{ $(fun st => exists m, P (X !-> m ; st) /\
                st X = aeval (X !-> m ; st) a) }}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 后果规则 *)

(** 有时我们从霍尔规则得到的前置条件和后置条件，
    并不完全是当前情形下想要的。
    它们可能在逻辑上等价，却具有不同的语法形式，
    无法与我们试图证明的目标归一。
    或者它们可能在逻辑上比需要的
    更弱（对前置条件）或更强（对后置条件）。 *)

(** 例如，

      {{(X = 3) [X |-> 3]}} X := 3 {{X = 3}},

    直接由赋值规则得出，而

      {{True}} X := 3 {{X = 3}}

    则不能。这个三元组是成立的，但它不是 [hoare_asgn] 的实例，
    因为 [True] 和 [(X = 3) [X |-> 3]] 不是语法上相等的断言。

    然而，它们在逻辑上是【等价】的，
    因此若一个三元组成立，另一个也必然成立。
    我们可以用下面的规则捕捉这一观察：

                {{P'}} c {{Q}}
                  P <<->> P'
             ---------------------
                {{P}} c {{Q}}
*)

(** 沿这个思路再进一步：加强一个成立三元组的前置条件，
    或减弱其后置条件，总能得到另一个成立的三元组。
    这一观察由两条【后果规则|Rule of Consequence】捕捉。

                {{P'}} c {{Q}}
                   P ->> P'
         -----------------------------   (hoare_consequence_pre)
                {{P}} c {{Q}}

                {{P}} c {{Q'}}
                  Q' ->> Q
         -----------------------------    (hoare_consequence_post)
                {{P}} c {{Q}}
*)

(** 下面是它们的形式化版本： *)

Theorem hoare_consequence_pre : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  unfold valid_hoare_triple, "->>".
  intros P P' Q c Hhoare Himp st st' Heval Hpre.
  apply Hhoare with (st := st).
  - assumption.
  - apply Himp. assumption.
Qed.

Theorem hoare_consequence_post : forall (P Q Q' : Assertion) c,
  {{P}} c {{Q'}} ->
  Q' ->> Q ->
  {{P}} c {{Q}}.
Proof.
  unfold valid_hoare_triple, "->>".
  intros P Q Q' c Hhoare Himp st st' Heval Hpre.
  apply Himp.
  apply Hhoare with (st := st).
  - assumption.
  - assumption.
Qed.

(** 例如，我们可以这样使用第一条后果规则：

    {{ True }} ->>
    {{ (X = 1) [X |-> 1] }}
      X := 1
    {{ X = 1 }}

    或者，形式化地…… *)

Example hoare_asgn_example1 :
  {{True}} X := 1 {{X = 1}}.
Proof.
  (* 已在课上完成 *)
  eapply hoare_consequence_pre.
  - apply hoare_asgn.
  - unfold "->>", assertion_sub, t_update; simpl.
    intros st _. reflexivity.
Qed.

(** 我们也可以用它来证明前面提到的示例。

    {{ X < 4 }} ->>
    {{ (X < 5)[X |-> X + 1] }}
      X := X + 1
    {{ X < 5 }}

   或者，形式化地…… *)

Example assertion_sub_example2 :
  {{X < 4}}
    X := X + 1
  {{X < 5}}.
Proof.
  (* 已在课上完成 *)
  eapply hoare_consequence_pre.
  - apply hoare_asgn.
  - unfold "->>", assertion_sub, t_update.
    intros st H. simpl in *. lia.
Qed.

(** 最后，这里有一条组合的后果规则，
    允许我们同时改变前置条件和后置条件。

                {{P'}} c {{Q'}}
                   P ->> P'
                   Q' ->> Q
         -----------------------------   (hoare_consequence)
                {{P}} c {{Q}}
*)

Theorem hoare_consequence : forall (P P' Q Q' : Assertion) c,
  {{P'}} c {{Q'}} ->
  P ->> P' ->
  Q' ->> Q ->
  {{P}} c {{Q}}.
Proof.
  intros P P' Q Q' c Htriple Hpre Hpost.
  apply hoare_consequence_pre with (P' := P').
  - apply hoare_consequence_post with (Q' := Q'); assumption.
  - assumption.
Qed.

(* ================================================================= *)
(** ** 自动化 *)

(** 我们迄今用霍尔三元组做的许多证明，
    都可以用【《逻辑基础》】[Auto] 一章中
    引入的【自动化|Automation】技术来简化。

    回想一下，我们可以告知 [auto] 策略在证明搜索过程中
    [unfold] 某些定义。下面为我们用到的定义和强制转换
    添加相应提示： *)

Hint Unfold assert_implies assertion_sub t_update : core.
Hint Unfold valid_hoare_triple : core.
Hint Unfold assert_of_Prop Aexp_of_nat Aexp_of_aexp : core.

(** 还要回想 [auto] 会搜索涉及 [intros] 和 [apply] 的证明。
    默认情况下，它将应用的定理包括任何局部假设，
    以及「core」【提示数据库|Hint Database】中的定理。 *)

(** 下面重写的 [hoare_consequence_pre] 证明
    似乎很适合采用这种自动化，
    因为它只用到了 [unfold]、[intros] 和 [apply]
    （也用了 [assumption]，但那只是应用一个假设）。 *)

Theorem hoare_consequence_pre' : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  unfold valid_hoare_triple, "->>".
  intros P P' Q c Hhoare Himp st st' Heval Hpre.
  apply Hhoare with (st := st).
  - assumption.
  - apply Himp. assumption.
Qed.

(** 然而，仅仅使用 [auto] 并不能完成证明。 *)

Theorem hoare_consequence_pre'' : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  auto. (* no progress *)
Abort.

(** 问题在于证明的 [apply Hhoare with...] 部分。
    没有我们的一些帮助，Rocq 无法弄清如何实例化 [st]。
    不过回想一下，许多策略都有利用【存在性变量|Existential Variable】
    推进证明的变体，即便常规版本会卡住，它们也能继续。

    这里，[eapply] 策略会引入一个存在性变量 [?st]
    作为 [st] 的占位符，
    而 [eassumption] 会在假设 [Heval] 中发现 [st] 时
    用 [st] 实例化 [?st]。
    通过使用 [eapply]，我们实质上是在告诉 Rocq：
    「耐心点：缺失的部分稍后会在证明中填上。」 *)

Theorem hoare_consequence_pre''' : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  unfold valid_hoare_triple, "->>".
  intros P P' Q c Hhoare Himp st st' Heval Hpre.
  eapply Hhoare.
  - eassumption.
  - apply Himp. assumption.
Qed.

(** [eauto] 策略会在其证明搜索中使用 [eapply]。
    所以，整个证明实际上只需一行就能完成。 *)

Theorem hoare_consequence_pre'''' : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  eauto.
Qed.

(** 当然，若未经历过 [hoare_consequence_pre] 的
    原始证明、没看过它用了哪些策略，
    便很难预料 [eauto] 在这里就够用。
    但既然已知 [eauto] 在此处有效，
    它很可能对 [hoare_consequence_post] 也同样有效。 *)

Theorem hoare_consequence_post' : forall (P Q Q' : Assertion) c,
  {{P}} c {{Q'}} ->
  Q' ->> Q ->
  {{P}} c {{Q}}.
Proof.
  eauto.
Qed.

(** 我们也可以用 [eapply] 来简化之前作为
    后果规则示例证明过的 [hoare_asgn_example1]： *)

Example hoare_asgn_example1' :
  {{True}} X := 1 {{X = 1}}.
Proof.
  eapply hoare_consequence_pre. (* no need to state an assertion *)
  - apply hoare_asgn.
  - unfold "->>", assertion_sub, t_update.
    intros st _. simpl. reflexivity.
Qed.

(** 该证明的最后一个标号看起来也是自动化的候选。 *)

Example hoare_asgn_example1'' :
  {{True}} X := 1 {{X = 1}}.
Proof.
  eapply hoare_consequence_pre.
  - apply hoare_asgn.
  - auto.
Qed.

(** 现在我们有了相当不错的证明脚本：
    它只需指明要用哪些霍尔规则，
    其余的底层细节留给 Rocq 弄清。 *)

(** 到这里可能已经很明显：
    若把 [hoare_consequence_pre] 和 [hoare_asgn]
    加入提示数据库，【整个】证明都可自动化。
    我们本章不会这样做，
    以便更好地理解霍尔规则何时以及如何被使用。
    在下一章 [Hoare2] 中，
    我们将更深入地探讨自动化证明整个霍尔三元组。 *)

(** 之前使用后果规则的另一个示例 [hoare_asgn_example2]
    需要多做一点工作才能自动化。
    我们可以用 [eapply] 简化第一行，
    但最后一个标号不能只用 [auto]，因为它需要 [lia]。 *)

Example assertion_sub_example2' :
  {{X < 4}}
    X := X + 1
  {{X < 5}}.
Proof.
  eapply hoare_consequence_pre.
  - apply hoare_asgn.
  - auto. (* no progress *)
    unfold "->>", assertion_sub, t_update.
    intros st H. simpl in *. lia.
Qed.

(** 我们引入自己的策略来处理那个标号
    以及示例 1 的标号： *)

Ltac assertion_auto :=
  try auto;  (* as in example 1, above *)
  try (unfold "->>", assertion_sub, t_update;
       intros; simpl in *; lia). (* as in example 2 *)

Example assertion_sub_example2'' :
  {{X < 4}}
    X := X + 1
  {{X < 5}}.
Proof.
  eapply hoare_consequence_pre.
  - apply hoare_asgn.
  - assertion_auto.
Qed.

Example hoare_asgn_example1''':
  {{True}} X := 1 {{X = 1}}.
Proof.
  eapply hoare_consequence_pre.
  - apply hoare_asgn.
  - assertion_auto.
Qed.

(** 我们再次得到了相当简洁的证明脚本。
    关于断言的证明中所有底层细节都被自动处理了。
    当然，[assertion_auto] 不能证明
    我们可能想知道的关于断言的一切，
    这里没有魔法！但它已经相当好了。 *)

(** **** 练习： 2 stars，标准 (hoare_asgn_examples_2)

    证明这些三元组。仿照上面的示例，
    尽量使你的证明脚本高度自动化。 *)

Example assertion_sub_ex1' :
  {{ X <= 5 }}
    X := 2 * X
  {{ X <= 10 }}.
Proof.
  (* 在这里填写 *) Admitted.

Example assertion_sub_ex2' :
  {{ 0 <= 3 /\ 3 <= 5 }}
    X := 3
  {{ 0 <= X /\ X <= 5 }}.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 顺序 + 赋值 *)

(** 这是一个同时涉及顺序和赋值的程序示例。
    注意 [hoare_seq] 与 [hoare_consequence_pre]
    以及 [eapply] 策略的结合使用。 *)

Example hoare_asgn_example3 : forall (a:aexp) (n:nat),
  {{a = n}}
    X := a;
    skip
  {{X = n}}.
Proof.
  intros a n. eapply hoare_seq.
  - (* right part of seq *)
    apply hoare_skip.
  - (* left part of seq *)
    eapply hoare_consequence_pre.
    + apply hoare_asgn.
    + assertion_auto.
Qed.

(** 非形式化地讲，展示顺序规则证明的一种好方式
    是将其写成【装饰程序|Decorated Program】，
    其中断言 [Q] 写在 [c1] 和 [c2] 之间：

              {{ a = n }}
     X := a
              {{ X = n }};    <--- decoration for Q
     skip
              {{ X = n }}
*)
(** 我们将在下一章更详细地回到装饰程序的想法。 *)

(** **** 练习： 2 stars，标准，特别有用 (hoare_asgn_example4)

    把这个「装饰程序」翻译成形式化证明：

                   {{ True }} ->>
                   {{ 1 = 1 }}
    X := 1
                   {{ X = 1 }} ->>
                   {{ X = 1 /\ 2 = 2 }};
    Y := 2
                   {{ X = 1 /\ Y = 2 }}

   注意「->>」装饰的使用，每个都标记了一次
   [hoare_consequence_pre] 的使用。

   我们已经为你开了头，提供了一次 [hoare_seq] 的使用，
   它显式地把 [X = 1] 确认为中间断言。 *)

Example hoare_asgn_example4 :
  {{ True }}
    X := 1;
    Y := 2
  {{ X = 1 /\ Y = 2 }}.
Proof.
  eapply hoare_seq with (Q := {{ X = 1 }}).
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (swap_exercise)

    写一个交换 [X] 和 [Y] 的值的 Imp 程序 [c]，
    并表明它满足下列规约：

      {{X <= Y}} c {{Y <= X}}

    你的证明不应使用 [unfold valid_hoare_triple]。

    提示：
       - 记住 Imp 命令需要用 <{...}> 括号括起来。
       - 记住赋值规则在「从后往前」应用时效果最好，
         即从后置条件到前置条件。
         因此最好从程序末尾开始，逆着往开头推进。
       - 记住 [eapply] 是你的好朋友。 *)

Definition swap_program : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Theorem swap_exercise :
  {{X <= Y}}
    swap_program
  {{Y <= X}}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，高级 (invalid_triple)

    表明

    {{ a = n }} X := 3; Y := a {{ Y = n }}

    对某些 [a] 和 [n] 而言不是成立的霍尔三元组。

    概念提示：想出一个使该三元组不成立的特定 [a] 和 [n]，
    然后用它们来完成证明。

    技术提示：下面的假设 [H] 以 [forall a n, ...] 开头，
    你需要用选定的特定 [a] 和 [n] 来实例化它。
    虽然可以用 [assert] 和 [apply] 做到，
    但你可能记得（见【《逻辑基础》】的 [Tactics.v]），
    Rocq 提供了更简便的策略 [specialize]。
    若写

       specialize H with (a := your_a) (n := your_n)

    则该假设会被实例化为 [your_a] 和 [your_n]。

    选好你的 [a] 和 [n] 后，按如下进行：
     - 用所给霍尔三元组的（假定的）成立性，
       推导出一个 [Y] 具有某值 [y1] 的状态 [st']
     - 用求值规则（[E_Seq] 和 [E_Asgn]）表明
       在同一个终止状态 [st'] 中 [Y] 具有【不同】的值 [y2]
     - [y1] 和 [y2] 都等于 [st' Y]，所以它们相等。
       但我们选择了它们不同，于是得到矛盾，
       从而完成证明。
 *)

Theorem invalid_triple : ~ forall (a : aexp) (n : nat),
    {{ a = n }}
      X := 3; Y := a
    {{ Y = n }}.
Proof.
  unfold valid_hoare_triple.
  intros H.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 条件语句 *)

(** 对条件命令进行推理，我们想要什么样的规则？

    当然，若同一个断言 [Q] 在执行任一分支之后都成立，
    则它在整个条件语句之后也成立。
    所以我们可能会想写：

              {{P}} c1 {{Q}}
              {{P}} c2 {{Q}}
      ---------------------------------
      {{P}} if b then c1 else c2 {{Q}}
*)

(** 然而，这相当弱。例如，用这条规则我们不能表明

     {{ True }}
       if X = 0
         then Y := 2
         else Y := X + 1
       end
     {{ X <= Y }}

   因为该规则并未告诉我们，
   在「then」和「else」分支中执行赋值时状态是怎样的。 *)

(** 幸运的是，我们可以说得更精确。
    在「then」分支中，我们知道布尔表达式 [b] 求值为 [true]，
    而在「else」分支中，我们知道它求值为 [false]。
    将这些信息纳入规则的前提后，
    我们在推理 [c1] 和 [c2] 的行为
    （即它们为何能确立后置条件 [Q]）时就有了更多依据。

              {{P /\   b}} c1 {{Q}}
              {{P /\ ~ b}} c2 {{Q}}
      ------------------------------------  (hoare_if)
      {{P}} if b then c1 else c2 end {{Q}}
*)

(** 要形式化地解释这条规则，还需要做一点工作。
    严格来说，[P /\ b] 是断言与布尔表达式的合取，
    无法通过类型检查。
    为此，我们需要一种方法，
    将任意 [bexp] [b] 形式化地「提升」为断言。
    我们把「布尔表达式 [b] 在给定状态下求值为 [true]」这一断言
    写作 [bassertion b]。 *)

Definition bassertion b : Assertion :=
  fun st => (beval st b = true).

Coercion bassertion : bexp >-> Assertion.

Arguments bassertion /.

(** 关于 [bassertion] 的一个有用事实： *)

Lemma bexp_eval_false : forall b st,
  beval st b = false -> ~ ((bassertion b) st).
Proof. congruence. Qed.

Hint Resolve bexp_eval_false : core.

(** 我们在 [Auto] 一章构建 [find_rwd] 策略时
    顺带提到过 [congruence] 策略。
    与 [find_rwd] 一样，[congruence] 能够自动发现假设中同时存在
    [beval st b = false] 与 [beval st b = true] 的矛盾，
    并用 [discriminate] 完成证明。 *)

(** 现在我们可以形式化条件语句的霍尔证明规则并证明其正确。 *)

Theorem hoare_if : forall P Q (b:bexp) c1 c2,
  {{ P /\ b }} c1 {{Q}} ->
  {{ P /\ ~ b}} c2 {{Q}} ->
  {{P}} if b then c1 else c2 end {{Q}}.
(** 也就是说（展开记号后）：

      Theorem hoare_if : forall P Q b c1 c2,
        {{fun st => P st /\ bassertion b st}} c1 {{Q}} ->
        {{fun st => P st /\ ~ (bassertion b st)}} c2 {{Q}} ->
        {{P}} if b then c1 else c2 end {{Q}}.
*)
Proof.
  intros P Q b c1 c2 HTrue HFalse st st' HE HP.
  inversion HE; subst; eauto.
Qed.

(* ----------------------------------------------------------------- *)
(** *** 示例 *)

(** 下面是一个形式化证明，
    表明我们用来引出该规则的程序满足我们想要的规约。 *)

Example if_example :
  {{True}}
    if (X = 0)
      then Y := 2
      else Y := X + 1
    end
  {{X <= Y}}.
Proof.
  apply hoare_if.
  - (* Then *)
    eapply hoare_consequence_pre.
    + apply hoare_asgn.
    + assertion_auto. (* no progress *)
      unfold "->>", assertion_sub, t_update, bassertion.
      simpl. intros st [_ H]. apply eqb_eq in H.
      rewrite H. lia.
  - (* Else *)
    eapply hoare_consequence_pre.
    + apply hoare_asgn.
    + assertion_auto.
Qed.

(** 和之前一样，若能消除所有与霍尔规则无关的底层证明脚本就更好了。
    遗憾的是，此前编写的 [assertion_auto] 策略尚不能完全胜任。
    查看 [if_example] 的证明即可看出原因：
    我们不得不展开定义 [bassertion]，
    并用到此前未曾需要的定理 [eqb_eq]。
    因此，让我们把这些内容加入策略，并顺手整理一下。 *)

Ltac assertion_auto' :=
  unfold "->>", assertion_sub, t_update, bassertion;
  intros; simpl in *;
  try rewrite -> eqb_eq in *; (* for equalities *)
  auto; try lia.

(** 现在证明相当精简了。 *)

Example if_example'' :
  {{True}}
    if X = 0
      then Y := 2
      else Y := X + 1
    end
  {{X <= Y}}.
Proof.
  apply hoare_if.
  - eapply hoare_consequence_pre.
    + apply hoare_asgn.
    + assertion_auto'.
  - eapply hoare_consequence_pre.
    + apply hoare_asgn.
    + assertion_auto'.
Qed.

(** 我们甚至可以再缩短一点。 *)

Example if_example''' :
  {{True}}
    if X = 0
      then Y := 2
      else Y := X + 1
    end
  {{X <= Y}}.
Proof.
  apply hoare_if; eapply hoare_consequence_pre;
    try apply hoare_asgn; try assertion_auto'.
Qed.

(** 对后面的证明，扩展 [assertion_auto'] 以处理不等式也会有帮助。 *)

Ltac assertion_auto'' :=
  unfold "->>", assertion_sub, t_update, bassertion;
  intros; simpl in *;
  try rewrite -> eqb_eq in *;
  try rewrite -> leb_le in *;  (* for inequalities *)
  auto; try lia.

(** **** 练习： 2 stars，标准 (if_minus_plus)

    用 [hoare_if] 证明下面的定理。
    不要使用 [unfold valid_hoare_triple]。
    我们刚定义的 [assertion_auto''] 策略可能有用。 *)

Theorem if_minus_plus :
  {{True}}
    if (X <= Y)
      then Z := Y - X
      else Y := X + Z
    end
  {{Y = X + Z}}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 练习：单侧条件 *)

(** 在这个练习中，我们考虑为 Imp 扩展形如 [if1 b then c end] 的
    「单侧条件」，其中 [b] 是布尔表达式，[c] 是命令。
    若 [b] 求值为 [true]，则执行命令 [c]；
    若 [b] 求值为 [false]，则 [if1 b then c end] 什么也不做。

    建议你在尝试后续练习之前先完成本题，
    它有助于巩固对本节内容的理解。 *)

(** 第一步是扩展命令语法并引入常规记号
    （我们已在单独的模块中为你做好，以免污染全局命名空间）。 *)

Module If1.

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CIf1 : bexp -> com -> com.

Notation "'if1' x 'then' y 'end'" :=
         (CIf1 x y)
             (in custom com at level 0, x custom com at level 99).
Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

(** **** 练习： 2 stars，标准，特别有用 (if1_ceval) *)

(** 给下面的关系 [ceval] 加入两条关于 [if1] 的新求值规则。
    让 [if] 的规则来指导你。 *)

Reserved Notation
         "st0 '=[' c ']=>' st1 '/' s"
         (at level 40, c custom com at level 99,
          st0 constr, st1 constr at next level,
          format "'[hv' st0  =[ '/  ' '[' c ']' '/' ]=>  st1 / s ']'").

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn  : forall st a1 n x,
      aeval st a1 = n ->
      st =[ x := a1 ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st  =[ c1 ]=> st'  ->
      st' =[ c2 ]=> st'' ->
      st  =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st  =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st  =[ while b do c end ]=> st''
(* 在这里填写 *)

where "st '=[' c ']=>' st'" := (ceval c st st').

Hint Constructors ceval : core.

(** 若你正确定义了 [if1] 的规则，
    则下列单元测试只需 [eauto] 即可证明。 *)

Example if1true_test :
  empty_st =[ if1 X = 0 then X := 1 end ]=> (X !-> 1).
Proof. (* 在这里填写 *) Admitted.

Example if1false_test :
  (X !-> 2) =[ if1 X = 0 then X := 1 end ]=> (X !-> 2).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** 现在我们必须重复霍尔三元组的定义和记号，
    使它们使用更新后的 [com] 类型。 *)

Definition valid_hoare_triple
           (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  forall st st',
       st =[ c ]=> st' ->
       P st  ->
       Q st'.

Hint Unfold valid_hoare_triple : core.

Notation "{{ P }} c {{ Q }}" :=
  (valid_hoare_triple P c Q)
    (at level 2, P custom assn at level 99, c custom com at level 99, Q custom assn at level 99)
    : hoare_spec_scope.

(** **** 练习： 2 stars，标准 (hoare_if1) *)

(** 请设计一条关于 [if1] 的霍尔逻辑证明规则，
    并参照 [hoare_if]，陈述和证明名为 [hoare_if1] 的定理以表明该规则成立。
    请尽量使规则【完备】，即能证明尽可能多的单侧条件程序的正确性；
    同时保持规则是【组合式】的：
    前提中出现的任何 Imp 命令，
    在语法上都应是结论中命令的一部分。

    提示：若 Rocq 难以将规则的某部分解析为断言，
    可手动指明其属于断言作用域。
    例如，若想让 [e] 被解析为断言，
    就将其写作 [(e)%assertion]。 *)

(* 在这里填写 *)

(** 例如（[hoare_if1_good]），你的规则应当足够强，
    能表明下列霍尔三元组成立：

  {{ X + Y = Z }}
    if1 Y <> 0 then
      X := X + Y
    end
  {{ X = Z }}
*)
(* 不要修改下面这行： *)
Definition manual_grade_for_hoare_if1 : option (nat*string) := None.
(** [] *)

(** 在下一个练习之前，我们需要为新的 [com] 类型
    重述后果规则（对前置条件）和赋值的霍尔规则。 *)

Theorem hoare_consequence_pre : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  eauto.
Qed.

Theorem hoare_asgn : forall Q X a,
  {{Q [X |-> a]}} (X := a) {{Q}}.
Proof.
  intros Q X a st st' Heval HQ.
  inversion Heval; subst.
  auto.
Qed.

(** **** 练习： 2 stars，标准 (hoare_if1_good) *)

(** 用你的 [if1] 规则证明下列（成立的）霍尔三元组。

    提示：[assertion_auto''] 仍能帮你完成大部分
    （但非全部）自动化证明；
    你可以手动补全剩余部分，或进一步调整该策略。

    提示：若看到类似 [Unable to unify "Imp.ceval
    Imp.CSkip st st'" with...] 的报错，
    可能意味着你使用了本练习之前定义的定理
    （如 [hoare_skip]），却未针对带 [if1] 的新版 Imp
    重新证明。 *)

Lemma hoare_if1_good :
  {{ X + Y = Z }}
    if1 Y <> 0 then
      X := X + Y
    end
  {{ X = Z }}.
Proof. (* 在这里填写 *) Admitted.
(** [] *)

End If1.

(* ================================================================= *)
(** ** While 循环 *)

(** [while] 循环的霍尔规则基于【命令不变式|Command Invariant】
    （或简称【不变式|Invariant】）的想法。
    命令不变式是一个断言：只要它在执行命令之前为真，
    执行命令之后就保证仍为真。

    也就是说，若

      {{P}} c {{P}}

    成立，则称断言 [P] 是 [c] 的命令不变式。
    注意，命令不变式在 [c] 执行中途
    可能暂时为假，但在 [c] 结束时必须重新成立。 *)

(** 作为 [while] 规则的第一次尝试，我们可以试：

             {{P}} c {{P}}
      ---------------------------
      {{P} while b do c end {{P}}

    这条规则是成立的：若 [P] 是 [c] 的命令不变式
    （如前提所要求），则无论循环体执行多少次，
    循环结束时 [P] 都必为真。

    但这条规则也遗漏了两个关键信息。
    首先，循环在 [b] 变为假时终止。
    所以我们可以加强结论中的后置条件：

              {{P}} c {{P}}
      ---------------------------------
      {{P} while b do c end {{P /\ ~b}}

    其次，循环体只在 [b] 为真时才执行。
    所以我们也可以加强前提中的前置条件：

            {{P /\ b}} c {{P}}
      --------------------------------- (hoare_while)
      {{P} while b do c end {{P /\ ~b}}
*)

(** 这就是霍尔 [while] 规则。
    注意它结合了 [skip] 与条件语句的特点：

    - 若循环体执行零次，该规则就如同 [skip]，
      前置条件得以保留并成为后置条件的一部分。

    - 如同条件语句，我们可以假定进入子命令时
      守卫 [b] 成立。 *)

Theorem hoare_while : forall P (b:bexp) c,
  {{P /\ b}} c {{P}} ->
  {{P}} while b do c end {{P /\ ~ b}}.
Proof.
  intros P b c Hhoare st st' Heval HP.
  (* 我们对 [Heval] 做归纳，因为在「继续循环」的情形中，
     它的假设谈论的是整个循环而不仅仅是 [c]。
     [remember] 用来把原始命令保留在假设中；
     否则它会在 [induction] 中丢失。
     通过使用 [inversion]，我们清除了除涉及 [while]
     以外的所有情形。 *)
  remember <{while b do c end}> as original_command eqn:Horig.
  induction Heval;
    try (inversion Horig; subst; clear Horig);
    eauto.
Qed.

(** 若

      {{P /\ b}} c {{P}}

    是成立的霍尔三元组，则称 [P] 是 [while b do c end] 的
    【循环不变式|Loop Invariant】。

    这意味着每次执行循环体后，
    [P] 在循环体结束时都将为真。
    若 [P] 与 [b] 矛盾，
    则因前置条件为假，该条件平凡成立。

    例如，[X = 0] 是

      while X = 2 do X := 1 end

    的一个循环不变式，
    因为程序永远不会进入循环。 *)

(** 程序

    while Y > 10 do Y := Y - 1; Z := Z + 1 end

    有一个有趣的循环不变式：

    X = Y + Z

    注意这与循环守卫不矛盾，
    但它也不是

    Y := Y - 1; Z := Z + 1

    的命令不变式。
    若 X = 5、Y = 0 且 Z = 5，
    运行该命令会把 Y + Z 设为 6。
    循环守卫 [Y > 10] 保证了这不会发生。
    我们将在下一章看到许多这样的循环不变式。
*)

Example while_example :
  {{X <= 3}}
    while (X <= 2) do
      X := X + 1
    end
  {{X = 3}}.
 Proof.
  eapply hoare_consequence_post.
  - apply hoare_while.
    eapply hoare_consequence_pre.
    + apply hoare_asgn.
    + assertion_auto''.
  - assertion_auto''.
Qed.

(** 若循环永不停机，则任意后置条件都成立。 *)

Theorem always_loop_hoare : forall Q,
  {{True}} while true do skip end {{Q}}.
Proof.
  intros Q.
  eapply hoare_consequence_post.
  - apply hoare_while. apply hoare_post_true. auto.
  - simpl. intros st [Hinv Hguard]. congruence.
Qed.

(** 当然，只要记住 [valid_hoare_triple] 的定义
    （后置条件【只】在命令停机时才须成立），
    这一结果就不足为奇。
    若命令不停机，我们就可以证明任意后置条件。

    霍尔规则只规定命令【若】停机会发生什么，
    而不证明它们必然停机；
    这类逻辑称为【部分】正确性逻辑。
    此外也可以给出【完全】正确性的霍尔规则，
    额外要求命令必须停机，
    但完全正确性超出了本教材的范围。 *)

(* ----------------------------------------------------------------- *)
(** *** 练习：[REPEAT] *)

(** **** 练习： 4 stars，高级，可选 (hoare_repeat)

    在这个练习中，我们将给命令语言加入一个新命令：
    [REPEAT] c [until] b [end]。
    你将写出 [REPEAT] 的求值规则，
    并为涉及它的程序在语言中加入一条新的霍尔规则。
    （你可能记得求值规则在 [Auto] 一章的
    一个示例中给出。试着自己在这里想出来，别偷看。） *)

Module RepeatExercise.

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CRepeat : com -> bexp -> com.

(** [REPEAT] 的行为类似 [while]，
    区别在于循环守卫是在每次执行循环体【之后】检查的，
    且只要守卫保持【假】，循环就会重复。
    因此，循环体至少会执行一次。 *)

Notation "'repeat' e1 'until' b2 'end'" :=
          (CRepeat e1 b2)
              (in custom com at level 0,
               e1 custom com at level 99, b2 custom com at level 99).
Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

(** 给下面的 [ceval] 加入 [REPEAT] 的新规则。
    你可以用 [while] 的规则作指导，
    但记住 [REPEAT] 的循环体应总是至少执行一次，
    且循环在守卫变为真时结束。 *)

Inductive ceval : state -> com -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn  : forall st a1 n x,
      aeval st a1 = n ->
      st =[ x := a1 ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st  =[ c1 ]=> st'  ->
      st' =[ c2 ]=> st'' ->
      st  =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st  =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st  =[ while b do c end ]=> st''
(* 在这里填写 *)

where "st '=[' c ']=>' st'" := (ceval st c st').

(** 上面的一些定义抄到这里，使它们使用新的 [ceval]。 *)

Definition valid_hoare_triple (P : Assertion) (c : com) (Q : Assertion)
                        : Prop :=
  forall st st', st =[ c ]=> st' -> P st -> Q st'.

Notation "{{ P }} c {{ Q }}" :=
  (valid_hoare_triple P c Q)
    (at level 2, P custom assn at level 99, c custom com at level 99, Q custom assn at level 99)
    : hoare_spec_scope.

(** 为确保你正确写出了 [repeat] 的求值规则，
    证明 [ex1_repeat] 正确求值。 *)

Definition ex1_repeat :=
  <{ repeat
       X := 1;
       Y := Y + 1
     until (X = 1) end }>.

Theorem ex1_repeat_works :
  empty_st =[ ex1_repeat ]=> (Y !-> 1 ; X !-> 1).
Proof.
  (* 在这里填写 *) Admitted.

(** 现在陈述并证明一个定理 [hoare_repeat]，
    表达 [repeat] 命令的一条合适的证明规则。
    以 [hoare_while] 为模型，
    试着让你的规则尽可能精确。 *)

(* 在这里填写 *)

(** 为获得满分，请（非形式化地）确保
    你的规则能证明下列成立的霍尔三元组：

  {{ X > 0 }}
    repeat
      Y := X;
      X := X - 1
    until X = 0 end
  {{ X = 0 /\ Y > 0 }}
*)

End RepeatExercise.

(* 不要修改下面这行： *)
Definition manual_grade_for_hoare_repeat : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 总结 *)

(** 到目前为止，我们已经引入了霍尔逻辑
    作为推理 Imp 程序的工具。

    霍尔逻辑的规则如下：

             --------------------------- (hoare_asgn)
             {{Q [X |-> a]}} X:=a {{Q}}

             --------------------  (hoare_skip)
             {{ P }} skip {{ P }}

               {{ P }} c1 {{ Q }}
               {{ Q }} c2 {{ R }}
              ----------------------  (hoare_seq)
              {{ P }} c1;c2 {{ R }}

              {{P /\   b}} c1 {{Q}}
              {{P /\ ~ b}} c2 {{Q}}
      ------------------------------------  (hoare_if)
      {{P}} if b then c1 else c2 end {{Q}}

               {{P /\ b}} c {{P}}
        -----------------------------------  (hoare_while)
        {{P}} while b do c end {{P /\ ~ b}}

                {{P'}} c {{Q'}}
                   P ->> P'
                   Q' ->> Q
         -----------------------------   (hoare_consequence)
                {{P}} c {{Q}}
*)

(** 本章的主要任务是【定义】霍尔逻辑的规则，
    并证明其可靠性。
    此后，我们便可在霍尔逻辑【之内】开展工作，
    证明特定程序满足特定的霍尔三元组。
    在下一章中，我们将看到如何用霍尔逻辑证明
    更有趣的程序满足相应的规约。

    关键在于，我们将不再 [unfold] 霍尔三元组的定义，
    而是将霍尔逻辑的规则视为推理程序的封闭体系。 *)

(* ################################################################# *)
(** * 附加练习 *)

(* ================================================================= *)
(** ** Havoc *)

(** 在这个练习中，我们将为 [HAVOC] 命令推导证明规则。
    它类似于 [Imp] 一章中的非确定性 [any] 表达式。

    首先，我们把这项工作放在一个单独的模块中，
    并回顾 Himp 命令的语法和大步语义。 *)

Module Himp.

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CHavoc : string -> com.

Notation "'havoc' l" := (CHavoc l)
                          (in custom com at level 60, l constr at level 0).
Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn  : forall st a1 n x,
      aeval st a1 = n ->
      st =[ x := a1 ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st  =[ c1 ]=> st'  ->
      st' =[ c2 ]=> st'' ->
      st  =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st  =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st  =[ while b do c end ]=> st''
  | E_Havoc : forall st x n,
      st =[ havoc x ]=> (x !-> n ; st)

where "st '=[' c ']=>' st'" := (ceval c st st').

Hint Constructors ceval : core.

(** 霍尔三元组的定义与之前完全一样。 *)

Definition valid_hoare_triple (P:Assertion) (c:com) (Q:Assertion) : Prop :=
  forall st st', st =[ c ]=> st' -> P st -> Q st'.

Hint Unfold valid_hoare_triple : core.

Notation "{{ P }} c {{ Q }}" :=
  (valid_hoare_triple P c Q)
    (at level 2, P custom assn at level 99, c custom com at level 99, Q custom assn at level 99)
    : hoare_spec_scope.

(** 前置条件的后果规则与之前完全一样。 *)

Theorem hoare_consequence_pre : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof. eauto. Qed.

(** **** 练习： 3 stars，高级 (hoare_havoc) *)

(** 通过定义 [havoc_pre] 来补全下面 [HAVOC] 命令的霍尔规则，
    并证明所得规则是正确的。 *)

Definition havoc_pre (X : string) (Q : Assertion) (st : total_map nat) : Prop
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Theorem hoare_havoc : forall (Q : Assertion) (X : string),
  {{ $(havoc_pre X Q) }} havoc X {{ Q }}.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (havoc_post)

    在不改变所给命令的前提下完成下列证明。
    若发现无法完成，可能是你对 [havoc_pre] 的定义过强；
    请设法放宽它，使 [havoc_post] 可被证明。

    提示：我们构建的 [assertion_auto] 策略在这里帮不了你。
    你需要手动进行。 *)

Theorem havoc_post : forall (P : Assertion) (X : string),
  {{ P }} havoc X {{ $(fun st => exists (n:nat), ({{P [X |-> n] }}) st) }}.
Proof.
  intros P X. eapply hoare_consequence_pre.
  - apply hoare_havoc.
  - (* 在这里填写 *) Admitted.

(** [] *)

End Himp.

(* ================================================================= *)
(** ** 断言与假定 *)

(** **** 练习： 4 stars，标准 (assert_vs_assume)

    在这个练习中，我们将为 Imp 扩展 [assert] 和 [assume]
    两条命令。二者都用来表明程序执行到此处时
    某个断言应当成立，但有如下区别：

    - 若 [assert] 语句失败，
      程序会进入错误状态并退出。

    - 若 [assume] 语句失败，程序根本无法求值；
      换言之，程序卡住了，不存在终止状态。

    新的命令集如下： *)

Module HoareAssertAssume.

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CAssert : bexp -> com
  | CAssume : bexp -> com.

Notation "'assert' l" := (CAssert l)
                           (in custom com at level 8, l custom com at level 0).
Notation "'assume' l" := (CAssume l)
                          (in custom com at level 8, l custom com at level 0).
Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

(** 为了定义 [assert] 和 [assume] 的行为，
    我们需要引入表示错误的记号，以指明某个断言失败。
    因此我们修改 [ceval] 关系，
    将起始状态关联至终止状态或错误。
    [result] 类型表示程序的最终结果，
    要么是正常状态，要么是错误： *)

Inductive result : Type :=
  | RNormal : state -> result
  | RError : result.

(** 现在我们准备给出新语言的 ceval 关系。 *)

Inductive ceval : com -> state -> result -> Prop :=
  (* 稍加修改的旧有规则 *)
  | E_Skip : forall st,
      st =[ skip ]=> RNormal st
  | E_Asgn  : forall st a1 n x,
      aeval st a1 = n ->
      st =[ x := a1 ]=> RNormal (x !-> n ; st)
  | E_SeqNormal : forall c1 c2 st st' r,
      st  =[ c1 ]=> RNormal st' ->
      st' =[ c2 ]=> r ->
      st  =[ c1 ; c2 ]=> r
  | E_SeqError : forall c1 c2 st,
      st =[ c1 ]=> RError ->
      st =[ c1 ; c2 ]=> RError
  | E_IfTrue : forall st r b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> r ->
      st =[ if b then c1 else c2 end ]=> r
  | E_IfFalse : forall st r b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> r ->
      st =[ if b then c1 else c2 end ]=> r
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> RNormal st
  | E_WhileTrueNormal : forall st st' r b c,
      beval st b = true ->
      st  =[ c ]=> RNormal st' ->
      st' =[ while b do c end ]=> r ->
      st  =[ while b do c end ]=> r
  | E_WhileTrueError : forall st b c,
      beval st b = true ->
      st =[ c ]=> RError ->
      st =[ while b do c end ]=> RError
  (* Assert 和 Assume 的规则 *)
  | E_AssertTrue : forall st b,
      beval st b = true ->
      st =[ assert b ]=> RNormal st
  | E_AssertFalse : forall st b,
      beval st b = false ->
      st =[ assert b ]=> RError
  | E_Assume : forall st b,
      beval st b = true ->
      st =[ assume b ]=> RNormal st

where "st '=[' c ']=>' r" := (ceval c st r).

(** 我们重新定义霍尔三元组：
    现在 [{{P}} c {{Q}}] 表示，
    只要 [c] 从满足 [P] 的状态启动并以结果 [r] 停机，
    [r] 就不是错误，且其状态满足 [Q]。 *)

Definition valid_hoare_triple
           (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  forall st r,
     st =[ c ]=> r  -> P st  ->
     (exists st', r = RNormal st' /\ Q st').

Notation "{{ P }} c {{ Q }}" :=
  (valid_hoare_triple P c Q)
    (at level 2, P custom assn at level 99, c custom com at level 99, Q custom assn at level 99)
    : hoare_spec_scope.

(** 为测试你对这一修改的理解，
    请给出一组能被 [assume] 语句满足、
    却不能被 [assert] 语句满足的前置条件和后置条件。 *)

Theorem assert_assume_differ : exists (P:Assertion) b (Q:Assertion),
       ({{P}} assume b {{Q}})
  /\ ~ ({{P}} assert b {{Q}}).
(* 在这里填写 *) Admitted.

(** 然后证明：任何关于 [assert] 的成立三元组，
    将 [assert] 换成 [assume] 后依然成立。 *)

Theorem assert_implies_assume : forall P b Q,
     ({{P}} assert b {{Q}})
  -> ({{P}} assume b {{Q}}).
Proof.
(* 在这里填写 *) Admitted.

(** 接下来是适配到新语义的旧霍尔规则的证明，
    你无需修改它们。 *)

Theorem hoare_asgn : forall Q X a,
  {{Q [X |-> a]}} X := a {{Q}}.
Proof.
  unfold valid_hoare_triple.
  intros Q X a st st' HE HQ.
  inversion HE. subst.
  exists (X !-> aeval st a ; st). split; try reflexivity.
  assumption. Qed.

Theorem hoare_consequence_pre : forall (P P' Q : Assertion) c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  intros P P' Q c Hhoare Himp.
  intros st st' Hc HP. apply (Hhoare st st').
  - assumption.
  - apply Himp. assumption. Qed.

Theorem hoare_consequence_post : forall (P Q Q' : Assertion) c,
  {{P}} c {{Q'}} ->
  Q' ->> Q ->
  {{P}} c {{Q}}.
Proof.
  intros P Q Q' c Hhoare Himp.
  intros st r Hc HP.
  unfold valid_hoare_triple in Hhoare.
  assert (exists st', r = RNormal st' /\ Q' st').
  { apply (Hhoare st); assumption. }
  destruct H as [st' [Hr HQ'] ].
  exists st'. split; try assumption.
  apply Himp. assumption.
Qed.

Theorem hoare_seq : forall P Q R c1 c2,
  {{Q}} c2 {{R}} ->
  {{P}} c1 {{Q}} ->
  {{P}} c1;c2 {{R}}.
Proof.
  intros P Q R c1 c2 H1 H2 st r H12 Pre.
  inversion H12; subst.
  - eapply H1.
    + apply H6.
    + apply H2 in H3. apply H3 in Pre.
        destruct Pre as [st'0 [Heq HQ] ].
        inversion Heq; subst. assumption.
  - (* 找到矛盾的假设 *)
     apply H2 in H5. apply H5 in Pre.
     destruct Pre as [st' [C _] ].
     inversion C.
Qed.

(** 下面是其他证明规则（合理性检查） *)
Theorem hoare_skip : forall P,
     {{P}} skip {{P}}.
Proof.
  intros P st st' H HP. inversion H. subst.
  eexists. split.
  - reflexivity.
  - assumption.
Qed.

Theorem hoare_if : forall P Q (b:bexp) c1 c2,
  {{ P /\ b}} c1 {{Q}} ->
  {{ P /\ ~ b}} c2 {{Q}} ->
  {{P}} if b then c1 else c2 end {{Q}}.
Proof.
  intros P Q b c1 c2 HTrue HFalse st st' HE HP.
  inversion HE; subst.
  - (* b is true *)
    apply (HTrue st st').
    + assumption.
    + split; assumption.
  - (* b is false *)
    apply (HFalse st st').
    + assumption.
    + split.
      * assumption.
      * apply bexp_eval_false. assumption.
Qed.

Theorem hoare_while : forall P (b:bexp) c,
  {{P /\ b}} c {{P}} ->
  {{P}} while b do c end {{ P /\ ~b}}.
Proof.
  intros P b c Hhoare st st' He HP.
  remember <{while b do c end}> as wcom eqn:Heqwcom.
  induction He;
    try (inversion Heqwcom); subst; clear Heqwcom.
  - (* E_WhileFalse *)
    eexists. split.
    + reflexivity.
    + split; try assumption.
      apply bexp_eval_false. assumption.
  - (* E_WhileTrueNormal *)
    clear IHHe1.
    apply IHHe2.
    + reflexivity.
    + clear IHHe2 He2 r.
      unfold valid_hoare_triple in Hhoare.
      apply Hhoare in He1.
      * destruct He1 as [st1 [Heq Hst1] ].
        inversion Heq; subst.
        assumption.
      * split; assumption.
  - (* E_WhileTrueError *)
     exfalso. clear IHHe.
     unfold valid_hoare_triple in Hhoare.
     apply Hhoare in He.
     + destruct He as [st' [C _] ]. inversion C.
     + split; assumption.
Qed.

(** 最后，为 [assert] 和 [assume] 陈述霍尔规则，
    并用它们证明一个简单程序正确。
    把你的规则命名为 [hoare_assert] 和 [hoare_assume]。 *)

(* 在这里填写 *)

(** 用你的规则证明下列三元组。 *)

Example assert_assume_example:
  {{True}}
    assume (X = 1);
    X := X + 1;
    assert (X = 2)
  {{True}}.
Proof.
(* 在这里填写 *) Admitted.

End HoareAssertAssume.
(** [] *)



(* 2026-12-11 18:08 *)
