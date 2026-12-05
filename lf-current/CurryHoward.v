(** * CurryHoward: 柯里-霍华德对应的形式化开发 *)

(** 在 [ProofObjects] 中，我们了解到 Rocq 的策略会构造
    【证明对象|Proof Object】：即用 Rocq 的编程语言 Gallina 编写、
    用来操纵证据的程序。每个策略步骤都对应构造程序的一部分，
    而完成的证明则是一个完全构造好的项，其类型表达了待证的陈述。
    从这个意义上说，证明一个定理不只是逻辑推理，也是在编写程序。

    这一视角暗示着更深层的联系。一个命题的证明可以理解为这样一个程序：
    它把关于其假设的证据转换为关于其结论的证据。同样，函数把输入转换为
    输出。从这个观点看，程序可以视为证明，而程序的类型可以视为命题。
    程序与证明之间、类型与命题之间的这种关系，正是
    【柯里-霍华德对应|Curry-Howard Correspondence】的本质。

    在本章中，我们将使这种对应关系变得精确。我们不依赖 Rocq 内建的逻辑和
    【类型系统|Type System】，而是在 Rocq 内部定义我们自己的逻辑
    【证明系统|Proof System】以及程序的类型系统。然后我们证明：只要一个
    程序是【良类型|Well-Typed】的，就可以把它的类型翻译成一个命题，且该
    命题在相应的证明系统中可证。换句话说，
    【类型判定|Typing】的【推导|Derivation】可以被系统地转换为逻辑证明。
    反过来，我们还将证明：只要一个命题可证，就存在一个良类型程序，其类型
    对应于该命题。因此，程序与证明在双向相互对应。程序本身充当证明对象，
    正如在 Rocq 中那样，只是现在这种联系被显式而形式地建立起来。

    为什么这种对应如此令人兴奋？它表明逻辑与编程并不只是彼此类似，
    而是从根本上属于同一类结构，只是从两个不同的视角来看。逻辑联结词
    对应于程序构造，证明对应于可执行的程序。因此，编写正确的程序成为
    证明定理的一种形式，而证明定理也成为构造程序的一种方式。这种统一
    有助于解释 Rocq 这类系统为何如此运作，并且构成了编程语言与形式化
    验证中现代思想的基础。

    历史注记：Haskell B. Curry 在 1930 年代研究组合子逻辑时发现了这一
    对应关系。William A. Howard 后来于 1969 年将其移植到另一种逻辑系统，
    即【相继演算|Sequent Calculus】，并扩展了这一类比，说明计算对应于
    证明的化简。在此基础上，Per Martin-Löf 于 1970 年代发展了
    【构造性类型理论|Constructive Type Theory】（Rocq 本身正是建立在其上）。
    本章的表述沿用 [Sørensen and Urzyczyn 2006] (in Bib.v)。 *)

From Stdlib Require Import List String.
Import ListNotations.

(** 我们首先在一个只关注【蕴含|Implication】的设定中展开这一对应关系，
    随后再加入【合取|Conjunction】与【析取|Disjunction】。 *)

Module Implicational.

(* ################################################################# *)
(** * 逻辑 *)

(** 到目前为止，我们一直在用 Rocq 做逻辑，也就是使用 Rocq 对联结词
    （如合取和析取）的定义，以及它关于如何构造证明的规则。但为了使
    对应关系精确，我们需要改为做嵌入在 Rocq 之中的逻辑，即用归纳类型
    定义逻辑命题的语法，并用归纳定义的命题来定义证明规则。

    这里形式化的逻辑称为命题构造逻辑。它之所以是命题逻辑，是因为它不含
    量词；它之所以是构造性的，理由与我们在 [Logic] 中所学的相同：
    它不包含排中律（或与之等价的公理）。 *)

(* ================================================================= *)
(** ** 命题 *)

(** 我们首先对命题进行建模。

    - 【原子|Atom】是一个原子命题，就像我们在 Rocq 中习惯的 [P : Prop]
      里的 [P]。原子命题用 Rocq 的 [string] 命名。

    - 蕴含就是通常的 [P -> Q]。

    - 矛盾命题命名为 [false]。 *)

Inductive proposition :=
  | atom (id : string)
  | implies (p q : proposition)
  | false.

(** 由此出发，我们可以用其他命题来定义否定与真。 *)

Definition not (p : proposition) : proposition :=
  implies p false.

Definition true : proposition :=
  implies false false.

(** 下面是一些【命题|Proposition】的例子。 *)

Definition ex_P :=
  (* P -> P *)
  implies (atom "P") (atom "P").

Definition ex_PQ :=
  (* P -> Q -> P *)
  implies (atom "P") (implies (atom "Q") (atom "P")).

Definition ex_PQR :=
  (* (P -> Q -> R) -> (P -> Q) -> P -> R *)
  implies
    (implies (atom "P") (implies (atom "Q") (atom "R")))
    (implies (implies (atom "P") (atom "Q")) (implies (atom "P") (atom "R"))).

(* ================================================================= *)
(** ** 证明 *)

(** 什么是证明？一个证明为何正确或错误？在形式逻辑的研究中，
    证明系统是一组公理和推理规则，描述如何构成正确的证明。这里我们介绍
    一种称为【自然演绎|Natural Deduction】的证明系统。
    它基于【可证性|Provability】关系，该关系刻画一个命题何时可从一组
    假设得到证明。

    可证性关系写作 [A |- p]，其中 [p] 是命题，[A] 是命题集合（即假设），
    符号 [|-] 读作「证明」。该关系由以下推理规则定义，其中 [A, p] 表示
    [A] 与 [{p}] 的并集： *)

(**

        -------------------- (axiom)
              A, p |- p

              A, p |- q
        -------------------- (implies intro)
             A |- p -> q

        A |- p -> q   A |- p
        -------------------- (implies elim)
              A |- q

             A |- false
        -------------------- (false elim)
               A |- p

 *)

(** 这些规则可以这样理解：

    - 公理：从包含 [p] 的一组假设出发，可推出 [p] 是【可证|Provable】的，
      也就是说，[p]「依假设成立」。

    - 蕴含引入：若能在假设 [A, p] 下证明 [q]，则可推出 [p -> q] 在假设 [A]
      下可证。也就是说，[p -> q] 的证明就是把对 [p] 的假设转化为 [q] 的
      证明的方法。规则的名称表明蕴含联结词 [->] 是在结论中被引入的；
      前提中并没有它。

    - 蕴含消去：若能在 [A] 下既证明 [p -> q] 又证明 [p]，则可推出 [q] 在
      [A] 下可证。也就是说，既然存在把对 [p] 的假设转化为 [q] 的证明的
      方法，而 [p] 本身也有证明，那么把两者结合起来就能构造出 [q] 的证明。
      规则的名称表明 [->] 是在结论中被消去的；前提中本来含有它。这条规则通常
      称为「假言推理」（modus ponens）。

    - 假消去：若能在 [A] 下证明 [false]，则这组假设是不一致的，因此可以
      推出在 [A] 下能证明任何命题，包括任意命题 [p]。这就是「从假推出任意」
      （ex falso quodlibet）原则。注意，不存在假引入的推理规则，因为我们
      永远不应能从一组一致的假设出发证明 [false]。 *)

(** 把自然演绎的推理规则形式化到 Rocq 中相当直接。把假设集合表示为列表
    很方便，因为我们对这种类型已有丰富的经验。 *)

Inductive provable : list proposition -> proposition -> Prop :=
  | axiom : forall A p,
      In p A ->
      provable A p
  | implies_intro : forall A p q,
      provable (p :: A) q ->
      provable A (implies p q)
  | implies_elim : forall A p q,
      provable A (implies p q) ->
      provable A p ->
      provable A q
  | false_elim : forall A p,
      provable A false ->
      provable A p.

(** 这里是使用证明系统的一些示例。 *)

Example ex_P_provable : provable [] ex_P.
(*
         -------------------- (axiom)
                p |- p
         -------------------- (implies intro)
              |- p -> p
*)
Proof.
  unfold ex_P. apply implies_intro.
  apply axiom. simpl. left. reflexivity.
Qed.

Example ex_PQ_provable : provable [] ex_PQ.
(*
      ------------------- (axiom)
           P, Q |- P
      ------------------- (implies intro)
          P |- Q -> P
      ------------------- (implies intro)
        |- P -> Q -> P
*)
Proof.
  (* 已在课上完成 *)
  unfold ex_PQ. apply implies_intro. apply implies_intro.
  apply axiom. simpl. right. left. reflexivity.
Qed.

Example ex_mp : forall (P Q : string),
  provable [implies (atom P) (atom Q); (atom P)] (atom Q).
(*
    ------------------- (axiom)     -------------- (axiom)
    P -> Q, P |- P -> Q             P -> Q, P |- P
    ---------------------------------------------- (implies elim)
                   P -> Q, P |- Q
*)
Proof.
  (* 已在课上完成 *)
  intros P Q. apply implies_elim with (atom P).
  - apply axiom. simpl. left. reflexivity.
  - apply axiom. simpl. right. left. reflexivity.
Qed.

(** 使用了 [axiom] 规则后再对 [In] 进行推理相当繁琐。我们可以用下面这个
    小型自定义策略来自动完成。该策略中用到的技术将在 [Auto]（或
    [AltAuto]）中讲解。 *)

Ltac by_assumption :=
  constructor;
  repeat match goal with
  | |- In ?p (?h :: ?t) => simpl
  | |- (?x = ?y) \/ ?p => first [left; reflexivity | right]
  | |- False => idtac "by_assumption failed: not in assumptions"; fail
  end.

Example in_assumptions : provable [atom "P"] (atom "P").
Proof.
  by_assumption.
Qed.

Example not_in_assumptions : provable [atom "Q"] (atom "P").
Proof.
  by_assumption.
Abort.

Example ex_P_provable' : provable [] ex_P.
Proof.
  unfold ex_P. apply implies_intro.
  by_assumption.
Qed.

(** **** 练习： 2 stars，标准 (ex_PQR_provable) *)

(** 证明我们最初给出的第三个示例命题是可证的。首先作为热身，在 Rocq 中
    证明一个与它等价的命题。 *)

Theorem ex_PQR_provable_rocq : forall (P Q R : Prop),
  (P -> Q -> R) -> (P -> Q) -> P -> R.
Proof.
  (* 在这里填写 *) Admitted.

(** 其次，用自然演绎证明它。

    提示：先试着在纸上用推理规则画出推导。难点在于每次都要找到正确的
    命题来实例化 [implies_elim]。 *)

Theorem ex_PQR_provable_nd : provable [] ex_PQR.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (more_provable_propositions) *)

(** 证明下列每一个命题。 *)

Theorem implies_trans : forall (P Q R : string),
  provable []
  (implies (implies (atom P) (atom Q))
           (implies (implies (atom Q) (atom R))
                    (implies (atom P) (atom R)))).
Proof.
  (* 在这里填写 *) Admitted.

Theorem exfalso_quodlibet : forall (P : string),
  provable [] (implies false (atom P)).
Proof.
  (* 在这里填写 *) Admitted.

Theorem contrapositive : forall (P Q : string),
  provable []
  (implies (implies (atom P) (atom Q))
           (implies (not (atom Q)) (not (atom P)))).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 程序 *)

(** 正如我们刚刚把逻辑嵌入 Rocq，现在需要把一门
    【编程语言|Programming Language】嵌入 Rocq。也就是说，我们用
    【归纳类型|Inductive Type】为程序的【语法|Syntax】建模，并用归纳定义的
    命题为【类型检查|Type Checking】建模。

    我们形式化的语言是【简单类型纯 lambda 演算|Simply-Typed Pure Lambda Calculus】。
    它是函数式编程的一个小而富有表达力的核心：程序由变量、【函数|Function】
    和【函数应用|Function Application】组成。在这个细节层次上，程序与证明
    之间的对应可以被清晰地陈述并精确地证明。此外，这种演算已经抓住了带类型
    函数式语言背后的本质结构，因此这里得到的结果可以很好地推广到远超这一
    最小设定的范围。 *)

(* ================================================================= *)
(** ** 语法 *)

(** 我们首先为程序的类型建模。

    - 【类型变量|Type Variable】代表一个未知的类型，很像我们在 Rocq 中
      定义多态列表时用到的 [X : Type] 中的 [X]。我们同样用 Rocq 的
      [string] 作为标识符。

    - 【箭头|Arrow】表示函数类型，就像 Rocq 中的 [t1 -> t2]。 *)

Inductive type :=
  | tvar (id : string)
  | arrow (t1 t2 : type).

(** 接下来为程序【表达式|Expression】（又称【项|Term】）建模。

    - 与往常一样，我们有【变量|Variable】。

    - 函数（又称【抽象|Abstraction】）形如 Rocq 中的 [fun (x : t) => e]。
      它绑定一个变量，显式给出该变量的类型，并以一个表达式作为函数体。

    - 【应用|Application】把函数作用于实参，形如 Rocq 中的 [e1 e2]。 *)

Inductive expr :=
  | var (id : string)
  | abs (id : string) (t : type) (e : expr)
  | app (e1 e2 : expr).

(** 下面是一些程序的示例。 *)

Definition e_I : expr :=
  (* fun (x:T) => x *)
  abs "x" (tvar "T") (var "x").

Definition e_K : expr :=
  (* fun (x:T) (y:U) => x *)
  abs "x" (tvar "T") (abs "y" (tvar "U") (var "x")).

Definition e_S : expr :=
  (* fun (x:T->U->V) (y:T->U) (z:T) => x z (y z) *)
  abs "x" (arrow (tvar "T") (arrow (tvar "U") (tvar "V")))
    (abs "y" (arrow (tvar "T") (tvar "U"))
      (abs "z" (tvar "T")
        (app (app (var "x") (var "z"))
             (app (var "y") (var "z"))))).

(* ================================================================= *)
(** ** 类型检查 *)

(** 类型系统是一组公理和推理规则，用来判定一个程序是否良类型。由于
    我们的小型语言在 [abs] 语法中显式给出了每个变量的类型，为该语言构建
    类型系统相当容易。特别地，我们不需要推断任何类型。

    我们类型系统的基础是一个类型判定关系，写作 [E |- e : t]，其中 [e] 是
    表达式，[t] 是类型，[E] 是记录各变量类型的【类型环境|Type Environment】，
    而冒号照例读作「具有类型」。

    类型环境可以看作把标识符绑定到类型的【偏映射|Partial Map】。我们用
    [E, x:t] 表示包含 [E] 的全部绑定以及从 [x] 到 [t] 的绑定的映射。在该
    记号中，我们假定 [x] 尚未在 [E] 中绑定（不失一般性，因为变量可以
    按需重命名）。 *)

(** 类型判定关系由以下推理规则定义：

        ---------------------------------- (t-var)
                E, x : t |- x : t

              E, x : t1 |- e : t2
        ---------------------------------- (t-abs)
        E |- fun (x : t1) => e : t1 -> t2

        E |- e1 : t1 -> t2    E |- e2 : t1
        ---------------------------------- (t-app)
                 E |- e1 e2 : t2

 *)

(** 这些规则可以这样理解：

    - T-Var：若类型环境把 [x] 绑定到 [t]，则在该环境中 [x] 具有类型 [t]。

    - T-Abs：若 [e] 在把 [x] 绑定到 [t1] 的类型环境中具有类型 [t2]，
      则由抽象 [x] 得到的函数 [fun (x : t1) => e] 具有类型 [t1 -> t2]。

    - T-App：若 [e1] 是具有类型 [t1 -> t2] 的函数，且 [e2] 具有类型 [t1]，
      则把 [e1] 应用于输入 [e2] 得到类型为 [t2] 的输出。 *)

(** 作为偏映射的一种简单表示，我们使用【关联列表|Association List】，即一个
    由序对组成的列表，其中每个序对的第一个分量是【键|Key】，第二个分量是
    该键所绑定的值。为简单起见，我们省略了禁止重复键的检查。 *)

Definition tenv := list (string * type).

(** 类型系统的【推理规则|Inference Rule】形式化到 Rocq 中相当直接。 *)

Inductive hastype : tenv -> expr -> type -> Prop :=
  | t_var : forall E x t,
      In (x, t) E ->
      hastype E (var x) t
  | t_abs : forall E x t1 e t2,
      hastype ((x, t1) :: E) e t2 ->
      hastype E (abs x t1 e) (arrow t1 t2)
  | t_app : forall E e1 t1 t2 e2,
      hastype E e1 (arrow t1 t2) ->
      hastype E e2 t1 ->
      hastype E (app e1 e2) t2.

(** 上面给出的示例程序都是良类型的。我们的 [by_assumption] 策略对关联列表
    同样适用。 *)

Example e_I_typable :
  hastype [] e_I (arrow (tvar "T") (tvar "T")).
(*
        ---------------------------- (t-var)
               x : T |- x : T
        ---------------------------- (t-abs)
        |- fun (x : T) => x : T -> T
*)
Proof.
  unfold e_I. apply t_abs. by_assumption.
Qed.

Example e_K_typable :
  hastype [] e_K (arrow (tvar "T") (arrow (tvar "U") (tvar "T"))).
(*
      ------------------------------------------------ (t-var)
                   x : T, y : U |- x : T
      ------------------------------------------------ (t-abs)
            x : T |- fun (y : U) => x : U -> T
      ------------------------------------------------ (t-abs)
      |- fun (x : T) => fun (y : U) => x : T -> U -> T
*)
Proof.
  (* 已在课上完成 *)
  unfold e_K. apply t_abs. apply t_abs. by_assumption.
Qed.

(** **** 练习： 2 stars，标准 (e_S_typable) *)

(** 证明上面第三个示例程序是【可类型化|Typable】的。
    提示：先试着在纸上画出证明。 *)

Theorem e_S_typable :
  hastype [] e_S
    (arrow (arrow (tvar "T") (arrow (tvar "U") (tvar "V")))
           (arrow (arrow (tvar "T") (tvar "U"))
                  (arrow (tvar "T") (tvar "V")))).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (more_typable_programs) *)

Definition prog_B :=
  (abs "g" (arrow (tvar "Y") (tvar "Z"))
    (abs "f" (arrow (tvar "X") (tvar "Y"))
      (abs "x" (tvar "X")
        (app (var "g") (app (var "f") (var "x")))))).

Theorem prog_B_typable : exists (T : type),
  hastype [] prog_B T.
Proof.
  (* 在这里填写 *) Admitted.

Definition prog_C :=
  (abs "f" (arrow (tvar "X") (arrow (tvar "Y") (tvar "Z" )))
    (abs "y" (tvar "Y")
      (abs "x" (tvar "X")
        (app (app (var "f") (var "x")) (var "y"))))).

Theorem prog_C_typable : exists (T : type),
  hastype [] prog_C T.
Proof.
  (* 在这里填写 *) Admitted.

Definition prog_W_type :=
  arrow (arrow (tvar "X") (arrow (tvar "X") (tvar "Y")))
        (arrow (tvar "X") (tvar "Y")).

Theorem prog_W_typable : exists (e : expr),
  hastype [] e prog_W_type.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 对应关系 *)

(** 借助可证性和【可类型性|Typability】的形式化，我们现在可以把
    柯里-霍华德对应精确化。我们不再把它当作非形式的类比，而是把证明系统的
    推理规则与类型系统的推理规则并排比较。

    核心思想是：每条逻辑规则都有一条对应的类型判定规则，并且类型判定推导
    可以看作带有额外计算内容的证明推导。为了看清这一点，我们并排考察这些
    规则，观察它们如何表达相同的底层结构。 *)

(* ================================================================= *)
(** ** 箭头消去 *)

(** 首先考虑消去箭头（无论它是函数类型箭头还是蕴含箭头）的规则： *)

(**

        E |- e1 : t1 -> t2    E |- e2 : t1
        ---------------------------------- (t-app)
                E |- e1 e2 : t2

            A |- p -> q         A |- p
        ---------------------------------- (implies elim)
                     A |- q

 *)

(** 观察若从 [t-app] 中擦除每个 [|-]（不含）到冒号（含）之间的全部内容，
    会得到什么： *)

(**

            E |- t1 -> t2       E |- t1
        ---------------------------------- (t-app-erased)
                     E |- t2

            A |- p -> q         A |- p
        ---------------------------------- (implies elim)
                     A |- q

 *)

(** 所得规则（即使它已不再是良构的类型判定规则）看起来与
    [implies elim] 完全相同。这绝非偶然！

    回想一下，我们可以把蕴含看作一种变换：它取 [p] 的证明，将其变换为
    [q] 的证明。同样，箭头类型也是一种变换：它取类型为 [t1] 的输入，
    将其变换为类型为 [t2] 的输出。

    因此，类型判定规则 [t-app] 表达的想法与可证性规则 [implies elim]
    相同，只是额外附上了完成该变换的代码 [e1]。 *)

(* ================================================================= *)
(** ** 蕴含引入 *)

(** 其次考虑引入箭头的规则： *)

(**

              E, x : t1 |- e : t2
        --------------------------------- (t-abs)
        E |- fun (x : t1) => e : t1 -> t2

                    A, p |- q
        --------------------------------- (implies intro)
                   A |- p -> q

 *)

(** 与之前一样，若从 [t-abs] 中擦除程序，就得到一条与 [implies intro]
    完全相同的规则： *)

(**

                   E, t1 |- t2
        --------------------------------- (t-abs-erased)
                  E |- t1 -> t2

                    A, p |- q
        --------------------------------- (implies intro)
                   A |- p -> q
*)

(** 同样，这绝非偶然。二者都表达了如何创建一个转换器，无论它是
    蕴含还是函数。类型判定规则 [t-abs] 只是更加明确，给出了实现该转换的
    代码 [fun (x : t1) => e]。 *)

(* ================================================================= *)
(** ** 假设 *)

(** 第三，也是最后，考虑涉及假设的规则，以及类型判定规则擦除后的样子： *)

(**

        ----------------- (t-var)
        E, x : t |- x : t

        ----------------- (t-var-erased)
            E, t |- t

        ----------------- (axiom)
            A, p |- p

 *)

(** 同样，[t-var-erased] 与其逻辑上的对应规则 [axiom] 看起来完全一样。
    这些规则表达的是同一条基本推理原理：「依假设」推理。 *)

(* ================================================================= *)
(** ** 证明对应关系 *)

(** 上面我们看到，从类型判定规则中擦除程序后，基本上只剩下可证性规则。
    因此，任何程序类型的推导也同时给出了对应命题可证性的推导。 *)

(** 例如，下面是程序类型 [X -> (Y -> X)] 的一个推导：

        ------------------------------------------------- (t-var)
                         x:X, y:Y |- x : X
        ------------------------------------------------- (t-abs)
                  x:X |- fun (y:Y) => x : Y -> X
        ------------------------------------------------- (t-abs)
        |- fun (x:X) => (fun (y:Y) => x)) : X -> (Y -> X)

而把该推导中的代码抹去后，剩下的就是 [X -> (Y -> X)] 可证性的一个推导：

        ---------------- (axiom)
            X, Y |- X
        ---------------- (implies introduction)
          X |- Y -> X
        ---------------- (implies introduction)
        |- X -> (Y -> X)

 *)

(** 因此，我们的逻辑证明系统规则与类型系统规则之间存在对应关系：

    - [axiom] 对应 [t_var]。

    - [implies_intro] 对应 [t_abs]。

    - [implies_elim] 对应 [t_app]。

    因此，逻辑联结词与编程语言特性之间也存在对应关系：

    - 【命题变量|Propositional Variable】对应【程序变量|Program Variable】。

    - 蕴含对应函数与应用。

 *)

(** 不过，我们为类型和命题设计的数据结构之间有一处小小的不匹配。可以用
    下面这个函数把类型转换为命题： *)

Fixpoint proposition_of_type (t : type) : proposition :=
  match t with
  | tvar x => atom x
  | arrow t1 t2 =>
    implies (proposition_of_type t1) (proposition_of_type t2)
  end.

Example pot_XY :
  proposition_of_type
    (arrow (tvar "X") (arrow (tvar "Y") (tvar "X")))
  =
    (implies (atom "X") (implies (atom "Y") (atom "X"))).
Proof. reflexivity. Qed.

(** 借助该函数，我们可以把类型环境转换为假设列表： *)

Definition assumptions_of_tenv (E : tenv) : list proposition :=
  map proposition_of_type (map snd E).

Example aot_XY :
  assumptions_of_tenv
    [("x"%string, tvar "X"); ("y"%string, tvar "Y")]
  =
    [atom "X"; atom "Y"].
Proof. reflexivity. Qed.

(** **** 练习： 2 stars，标准 (in_snd) *)

(** 下面的引理在后文的主定理中应当会派上用场。提示：对 [l] 归纳。 *)

Lemma in_snd : forall (X Y Z : Type) (x : X) (y : Y) (f : Y -> Z) (l : list (X*Y)),
  In (x, y) l -> In (f y) (map f (map snd l)).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (curry_howard) *)

(** 现在我们终于可以陈述柯里-霍华德对应两条主要定理中的第一条：
    在对 [E] 和 [t] 施加适当的转换函数之后，若 [E |- e : t]，则 [E |- t]。
    也就是说，程序的类型判定推导也给出相应命题的可证性推导。
    （两条主要定理中的第二条，我们留到本章末尾再讨论。）

    提示：对 [hastype] 的证据进行归纳。 *)

Theorem curry_howard : forall E e t,
  hastype E e t ->
  provable (assumptions_of_tenv E) (proposition_of_type t).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

End Implicational.

(* ################################################################# *)
(** * 将对应关系扩展到更大的系统 *)

Module Propositional.

(* ================================================================= *)
(** ** 逻辑：加入合取与析取 *)

(** 现在我们把这一开发扩展到含合取与析取的完整命题逻辑。 *)

Inductive proposition :=
  | atom (id : string)
  | implies (p q : proposition)
  | and (p q : proposition)
  | or (p q : proposition)
  | false.

Definition not (f : proposition) : proposition :=
  implies f false.

Definition true : proposition :=
  implies false false.

Definition iff (p q : proposition) :=
  and (implies p q) (implies q p).

(** 新的证明系统规则如下： *)

(**

        A |- p   A |- q
        --------------- (and intro)
          A |- p /\ q

        A |- p /\ q
        ----------- (and elim L)
          A |- p

        A |- p /\ q
        ----------- (and elim R)
          A |- q

          A |- p
        ----------- (or intro L)
        A |- p \/ q

          A |- q
        ----------- (or intro R)
        A |- p \/ q

        A, p |- r    A, q |- r    A |- p \/ q
        ------------------------------------- (or elim)
                      A |- r

 *)

(** 新规则可以这样理解：

    - 合取引入：若能从 [A] 证明 [p] 和 [q]，则可推出 [p /\ q] 可从 [A] 证明。
      也就是说，合取的证明由各组成部分的证明构成。

    - 合取消去（左）：若能从 [A] 证明 [p /\ q]，则可推出 [p] 可从 [A] 证明。
      也就是说，从合取的证明中可以提取出它的第一个组成部分。

    - 合取消去（右）：若能从 [A] 证明 [p /\ q]，则可推出 [q] 可从 [A] 证明。

    - 析取引入（左）：若能从 [A] 证明 [p]，则可推出 [p \/ q] 可从 [A] 证明。
      也就是说，要证明一个析取，只需证明其中一个组成部分，并指明证明的是
      哪一个（通过选择左规则还是右规则）。

    - 析取引入（右）：若能从 [A] 证明 [q]，则可推出 [p \/ q] 可从 [A] 证明。

    - 析取消去：若从 [A, p] 能证明 [r]，从 [A, q] 也能证明 [r]，并且我们还
      有 [p \/ q] 从 [A] 的证明，则可推出 [r] 可从 [A] 证明。也就是说，
      要使用析取的证明，必须考虑两种情况，即假设 [p] 与假设 [q]，并证明
      两种情况下都能得出相同的结论 [r]。 *)

(** 我们将其形式化如下。 *)

Inductive provable : list proposition -> proposition -> Prop :=
  (* 前四条规则来自此前的开发。 *)
  | axiom : forall A p,
      In p A ->
      provable A p
  | implies_intro : forall A p q,
      provable (p :: A) q ->
      provable A (implies p q)
  | implies_elim : forall A p q,
      provable A (implies p q) ->
      provable A p ->
      provable A q
  | false_elim : forall A p,
      provable A false ->
      provable A p
  (* 接下来的六条规则是新的。 *)
  | and_intro : forall A p q,
      provable A p ->
      provable A q ->
      provable A (and p q)
  | and_elim_L : forall A p q,
      provable A (and p q) ->
      provable A p
  | and_elim_R : forall A p q,
      provable A (and p q) ->
      provable A q
  | or_intro_L : forall A p q,
      provable A p ->
      provable A (or p q)
  | or_intro_R : forall A p q,
      provable A q ->
      provable A (or p q)
  | or_elim : forall A p q r,
      provable (p :: A) r ->
      provable (q :: A) r ->
      provable A (or p q) ->
      provable A r.

Ltac by_assumption :=
  constructor;
  repeat match goal with
  | |- In ?p (?h :: ?t) => simpl
  | |- (?x = ?y) \/ ?p => first [left; reflexivity | right]
  | |- False => idtac "by_assumption failed: not in assumptions"; fail
  end.

(** **** 练习： 2 stars，标准 (false_iff_inconsistency) *)

(** 证明 [false] 与【不一致性|Inconsistency】等价。 *)

Theorem false_iff_inconsistency : forall (p : proposition),
  provable [] (iff false (and p (not p))).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (and_comm) *)

(** 证明 [and] 可交换。 *)

Theorem and_comm : forall (p q : proposition),
  provable [] (iff (and p q) (and q p)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (or_comm) *)

(** 证明 [or] 可交换。 *)

Theorem or_comm : forall (p q : proposition),
  provable [] (iff (or p q) (or q p)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (and_distr_or) *)

(** 证明 [and] 对 [or] 满足分配律。 *)

Theorem and_distr_or : forall (p q r : proposition),
  provable [] (iff (and p (or q r)) (or (and p q) (and p r))).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (or_distr_and) *)

(** 证明 [or] 对 [and] 满足分配律。 *)

Theorem or_distr_and : forall (p q r : proposition),
  provable [] (iff (or p (and q r)) (and (or p q) (or p r))).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 程序：加入积、和与空类型 *)

(** 接下来我们把编程语言扩展，使其支持【序对|Pair】和【变体|Variant】。

    序对就像我们先前在 Rocq 中用过的两元素对，例如 [(1, true)]。序对的
    每个分量可能具有不同的类型。序对的类型是【积类型|Product Type】，
    非正式地写作 [t1 * t2]。我们引入【投影函数|Projection】[fst] 和 [snd]，
    分别返回序对的第一个和第二个分量。

    变体类似于如下的 Rocq 类型：

        Inductive sum (T1 T2 : Type) :=
        | inl : T1 -> sum T1 T2
        | inr : T2 -> sum T1 T2.

    也就是说，它有两个名为 [inl] 和 [inr] 的【构造子|Constructor】。二者都是
    所谓的【注入函数|Injection】，接受单个值并将其注入 [sum] 类型。[l] 和 [r]
    分别代表「left」和「right」，即该类型是位于和左侧的 [T1] 还是位于右侧的
    [T2]。因此，和类型的值就是类型 [T1] 的值或类型 [T2] 的值，并附带一个
    标记（即构造子）说明它来自哪个类型。非正式地，我们用 [T1 + T2] 表示
    和类型。

    为了使用 [sum]，我们加入了 [case] 表达式，它说明如何根据被检查的值是
    标记为 [inl] 还是 [inr] 来计算结果。非正式地，我们将其记作

        case e of (x1 : t1) => e1 | (x2 : t2) => e2 end

    这与如下的 Rocq 表达式非常相似：

        match e with (x1 : t1) => e1 | (x2 : t2) => e2 end

    其实我们很想用「match」来命名它，但这个词在 Rocq 中是保留字。[case]
    表达式需要类型标注，这样我们就不必担心类型推断或类型重建的问题。

    我们还借此机会引入一个新的类型和表达式，它们在很久之后才会用到，用于
    完成柯里-霍华德两条主要定理中的第二条。我们引入【空类型|Empty Type】，
    它没有任何值，对应于 [false] 命题。

    此外，我们引入 [magic] 程序：只要 [e : empty]，[magic t e] 就「神奇地」
    成为类型 [t] 的表达式。当然，这实际上不可能，因为 [empty] 类型没有任何
    值。[magic] 程序有点像类型转换，区别在于某些语言的类型转换允许毫无依据
    地任意转换，而 [magic] 的合理性来自一个不可能的前提，即空类型的一个值。 *)

Inductive type :=
  | tvar (id : string)
  | arrow (t1 t2 : type)
  | product (t1 t2 : type)
  | sum (t1 t2 : type)
  | empty.

Inductive expr :=
  | var (id : string)
  | abs (id : string) (t : type) (e : expr)
  | app (e1 e2 : expr)
  | magic (t : type) (e : expr)
  | pair (e1 e2 : expr)
  | fst (e : expr)
  | snd (e : expr)
  | inl (e1 : expr)
  | inr (e2 : expr)
  | case (e : expr) (id1 : string) (t1 : type) (e1 : expr)
                    (id2 : string) (t2 : type) (e2 : expr).

(** 新的类型系统规则如下： *)

(**

          E |- e : empty
        ------------------ (t-magic)
        E |- magic t e : t

        E |- e1 : t1    E |- e2 : t2
        ---------------------------- (t-pair)
        E |- pair e1 e2 : t1 * t2

        E |- e : t1 * t2
        ---------------- (t-fst)
        E |- fst e : t1

        E |- e : t1 * t2
        ---------------- (t-snd)
        E |- snd e : t2

              E |- e : t1
        -------------------- (t-inl)
        E |- inl e : t1 + t2

              E |- e : t2
        -------------------- (t-inr)
        E |- inr e : t1 + t2

        E |- e : t1 + t2   E, x1:t1 |- e1 : t   E, x2:t2 |- e2 : t
        ---------------------------------------------------------- (t-case)
        E |- case e of (x1 : t1) => e1 | (x2 : t2) => e2 end : t

 *)

(** 新规则可以这样理解：

    - T-Magic：若 [e] 的类型为 [empty]，则对任意 [t]，[magic t e] 的类型
      为 [t]。也就是说，从一个不可能的值（类型为 [empty]），我们可以产生
      任意类型的值。

    - T-Pair：若 [e1] 的类型为 [t1]，[e2] 的类型为 [t2]，则序对
      [pair e1 e2] 的类型为 [t1 * t2]。也就是说，序对把两个值打包在一起，
      每种类型各一个。

    - T-Fst：若 [e] 的类型为 [t1 * t2]，则 [fst e] 的类型为 [t1]。也就是说，
      从序对中可以提取它的第一个分量。

    - T-Snd：若 [e] 的类型为 [t1 * t2]，则 [snd e] 的类型为 [t2]。也就是说，
      从序对中可以提取它的第二个分量。

    - T-Inl：若 [e] 的类型为 [t1]，则对任意类型 [t2]，[inl e] 的类型为
      [t1 + t2]。也就是说，我们可以把一个值注入到【和类型|Sum Type】的左侧。

    - T-Inr：若 [e] 的类型为 [t2]，则对任意类型 [t1]，[inr e] 的类型为
      [t1 + t2]。也就是说，我们可以把一个值注入到和类型的右侧。

    - T-Case：若 [e] 的类型为 [t1 + t2]，并且若假设 [x1 : t1] 我们能证明
      [e1] 的类型为 [t]，假设 [x2 : t2] 我们能证明 [e2] 的类型为 [t]，则
      [case] 表达式的类型为 [t]。也就是说，要使用和类型的值，必须考虑两种
      可能性，每种注入对应一种，并确保两个分支产生相同类型的结果。 *)

(** 我们将其形式化如下。 *)

Definition tenv := list (string * type).

Inductive hastype : tenv -> expr -> type -> Prop :=
  (* 前三条规则来自此前的开发。 *)
  | t_var : forall E x t,
      In (x, t) E ->
      hastype E (var x) t
  | t_abs : forall E x t1 e t2,
      hastype ((x, t1) :: E) e t2 ->
      hastype E (abs x t1 e) (arrow t1 t2)
  | t_app : forall E e1 t1 t2 e2,
      hastype E e1 (arrow t1 t2) ->
      hastype E e2 t1 ->
      hastype E (app e1 e2) t2
  (* 接下来的七条规则是新的。 *)
  | t_magic : forall E e t,
      hastype E e empty ->
      hastype E (magic t e) t
  | t_pair : forall E e1 e2 t1 t2,
      hastype E e1 t1 ->
      hastype E e2 t2 ->
      hastype E (pair e1 e2) (product t1 t2)
  | t_fst : forall E e t1 t2,
      hastype E e (product t1 t2) ->
      hastype E (fst e) t1
  | t_snd : forall E e t1 t2,
      hastype E e (product t1 t2) ->
      hastype E (snd e) t2
  | t_inl : forall E e t1 t2,
      hastype E e t1 ->
      hastype E (inl e) (sum t1 t2)
  | t_inr : forall E e t1 t2,
      hastype E e t2 ->
      hastype E (inr e) (sum t1 t2)
  | t_case : forall E e x1 t1 e1 x2 t2 e2 t,
      hastype E e (sum t1 t2) ->
      hastype ((x1, t1) :: E) e1 t ->
      hastype ((x2, t2) :: E) e2 t ->
      hastype E (case e x1 t1 e1 x2 t2 e2) t.

(** **** 练习： 2 stars，标准 (swap_product) *)

(** 证明存在一个能交换积的程序。 *)

Theorem swap_product :
  forall (t1 t2 : type), exists (e : expr),
    hastype [] e (arrow (product t1 t2) (product t2 t1)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (swap_sum) *)

(** 证明存在一个能交换和的程序。 *)

Theorem swap_sum :
  forall (t1 t2 : type), exists (e : expr),
    hastype [] e (arrow (sum t1 t2) (sum t2 t1)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (product_of_sum__sum_of_product) *)

(** 证明存在一个能把积分配到和上的程序。 *)

Theorem product_of_sum__sum_of_product :
  forall (t1 t2 t3 : type), exists (e : expr),
    hastype [] e (arrow (product t1 (sum t2 t3))
                        (sum (product t1 t2) (product t1 t3))).
Proof. (* 在这里填写 *) Admitted.

(** [] *)


(* ================================================================= *)
(** ** 证明扩展后的对应 *)

(** 我们新增的规则也同样构成对应关系：

    - [false_elim] 对应 [t_magic]。
    - [and_intro] 对应 [t_pair]。
    - [and_elim_L] 对应 [t_fst]。
    - [and_elim_R] 对应 [t_snd]。
    - [or_intro_L] 对应 [t_inl]。
    - [or_intro_R] 对应 [t_inr]。
    - [or_elim] 对应 [t_case]。

    因此，逻辑联结词与编程语言特性之间存在扩展的对应关系：

    - （命题变量对应程序变量。）
    - （蕴含对应函数与应用。）
    - 假对应空类型。
    - 合取对应序对。
    - 析取对应变体。

 *)

(** 现在我们可以为扩展后的逻辑和编程语言重新证明柯里-霍华德两条主要
    定理中的第一条。首先扩展转换函数，把积转换为合取，把和转换为析取。 *)

Fixpoint proposition_of_type (t : type) : proposition :=
  match t with
  | tvar x => atom x
  | arrow t1 t2 =>
    implies (proposition_of_type t1) (proposition_of_type t2)
  | product t1 t2 =>
    and (proposition_of_type t1) (proposition_of_type t2)
  | sum t1 t2 =>
    or (proposition_of_type t1) (proposition_of_type t2)
  | empty => false
  end.

Definition assumptions_of_tenv (E : tenv) : list proposition :=
  map proposition_of_type (map Datatypes.snd E).

(** **** 练习： 3 stars，标准 (curry_howard_extended) *)

(** 程序的可类型性推导仍然给出相应命题的可证性推导。 *)

(** 提示：证明的前三个情形应当只需对你上一版本做最小改动即可通过；
    新增情形的难度应与之前的情形相近。 *)

Theorem curry_howard_extended : forall E e t,
  hastype E e t ->
  provable (assumptions_of_tenv E) (proposition_of_type t).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 对应的第二条主定理（进阶） *)

(** 到目前为止，我们已经证明：对 [E] 和 [t] 应用适当的转换函数后，
    若 [E |- e : t]，则 [E |- t]。也就是说，程序的可类型性推导也给出
    相应命题的可证性推导。

    反方向呢？能否从可证性推导得到可类型性推导？答案是肯定的，但需要
    更多的工作。原因在于，原来的方向通过从推导中擦除信息（即程序）来完成
    转换，而新的方向必须把缺失的程序合成出来。 *)

(** 首先定义一个函数，把命题转换为字符串表示。 *)

Fixpoint string_of_proposition (p : proposition) : string :=
  match p with
  | atom id => "(" ++ id ++ ")"
  | implies p q =>
    "(implies " ++ (string_of_proposition p) ++ " "
                ++ (string_of_proposition q) ++ ")"
  | and p q =>
    "(and " ++ (string_of_proposition p) ++ " "
            ++ (string_of_proposition q) ++ ")"
  | or p q =>
    "(or " ++ (string_of_proposition p) ++ " "
           ++ (string_of_proposition q) ++ ")"
  | false => "(false)"
  end.

(** 其次定义一个函数，把命题转换为与之对应的类型。 *)

Fixpoint type_of_proposition (p : proposition) : type :=
  match p with
  | atom id => tvar id
  | implies p q => arrow (type_of_proposition p) (type_of_proposition q)
  | and p q => product (type_of_proposition p) (type_of_proposition q)
  | or p q => sum (type_of_proposition p) (type_of_proposition q)
  | false => empty
  end.

(** 第三定义一个函数，把假设转换为类型环境。每个假设都会得到一个名字，
    即它转换成的字符串。 *)

Definition tenv_of_assumptions (A : list proposition) : tenv :=
  map (fun p => (string_of_proposition p, type_of_proposition p)) A.

(** 现在可以陈述柯里-霍华德两条主要定理中的第二条了。 *)

(** **** 练习： 4 stars，高级 (curry_howard_converse) *)

(** 证明若一个命题可证，则存在一个良类型程序，其类型与该命题相对应。 *)

(** 提示：对 [p] 可证的证据进行归纳。在（众多的）归纳情形中，
    先用归纳假设推导某些子表达式的存在，再把它们组装成一个具有所需类型的
    表达式。 *)

Theorem curry_howard_converse : forall A p,
  provable A p ->
  exists e, hastype (tenv_of_assumptions A) e (type_of_proposition p).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

End Propositional.

(* ################################################################# *)
(** * 进一步的扩展 *)

(** 柯里-霍华德对应远远超出了我们在本章中研究过的系统。我们在这里
    看到的，只是逻辑与编程之间更丰富联系的开端。

    还有许多其他逻辑构造对应于编程语言特性，包括：

    - 【经典公理|Classical Axiom】，对应于【控制流运算符|Control Flow Operator】
      （例如与异常、非局部跳转相关的机制）。

    - 【一阶全称量化|First-Order Universal Quantification】，对应于
      【依值类型|Dependent Type】，其中类型可以依赖于值。

    - 【一阶存在量化|First-Order Existential Quantification】，对应于
      【抽象类型|Abstract Type】，它隐藏实现细节。

    - 【二阶命题量化|Second-Order Propositional Quantification】，对应于
      【多态|Polymorphism】，即程序可以针对类型以通用方式编写。

    这些对应关系不只是有趣的巧合：它们构成了现代类型系统、证明助手
    以及构建可靠软件的技术基础。你在这里看到的这些思想，会重新出现在
    编程语言的设计、关键系统的验证，以及逻辑与计算交界处的持续研究中。

    深入的探讨请参见 [Sørensen and Urzyczyn 2006] (in Bib.v)。 *)

(* 2026-12-05 18:49 *)
