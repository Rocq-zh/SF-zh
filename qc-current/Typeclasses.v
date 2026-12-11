(** * Typeclasses: Rocq 中的类型类教程 *)

From Stdlib Require Import Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
Local Open Scope string.

(** 在实际编程中，我们常需将各类数据结构转换为字符串，以便打印输出、
    写入文件或序列化后通过网络传输。要实现这一目标，可以为每个基本类型编写
    字符串转换函数

       - [showBool : bool -> string]
       - [showNat : nat -> string]
       - 等等

    再为 [list] 和二元组等结构化类型编写【组合子|Combinator】，

       - [showList : {A : Type}
                     (A -> string) -> (list A) -> string]
       - [showPair : {A B : Type}
                     (A -> string) -> (B -> string) -> A * B -> string]

    将元素类型的字符串转换函数作为实参传入。完成这些准备后，便可像搭积木一样
    为更复杂的结构化类型组装出字符串转换函数：

       - [showListOfPairsOfNats = showList (showPair showNat showNat)]
 *)

(** 这种习惯用法虽能完成任务，但至少在两方面显得颇为笨拙。首先，它要求
    我们为所有字符串转换函数逐一命名（日后还得记住这些名字！），而事实上这些
    名字完全可以根据涉及的类型统一生成。此外，像 [showListOfPairsOfNats]
    这类转换函数的定义，总是能依据其类型以及少量基本转换函数和转换组合子，
    以十分机械的方式推导出来。

    Haskell 的设计者通过【类型类|Typeclass】解决了这种笨拙：类型类是一种指导
    【类型检查器|Typechecker】自动构造「类型驱动」函数的机制
    [Wadler and Blott 1989] (in Bib.v)。（尚不熟悉类型类的读者请注意：虽然这个词听
    起来有点像面向对象编程中的「类」，但这种表面关联颇具误导性。更好的类比是
    Java 等语言中的【接口|Interface】。不过，最好还是抛开面向对象的先入之见，
    以空杯心态来理解类型类！）

    许多现代语言设计都效仿了 Haskell，Rocq 也不例外。然而，由于 Rocq 的类型
    系统比 Haskell 丰富得多，且 Rocq 中的类型类不仅用于自动构造程序，还用于
    自动构造证明，因此 Rocq 中类型类的呈现方式远不如 Haskell 那般「透明」：
    要高效使用类型类，必须对其底层实现有相当深入的理解。Rocq 的类型类是一件
    强力工具：使用得当时，能让复杂的开发工作更加优雅、易于管理；可一旦出错，
    也会带来不少麻烦！

    本教程将介绍 Rocq 类型类的核心特性，解释其实现原理，概览 Rocq 标准库及
    其他社区库中一些实用的类型类，并汇总若干类型类使用的实践建议。 *)

(* ################################################################# *)
(** * 基础 *)

(* ================================================================= *)
(** ** 类与实例 *)

(** 为实现各类数据到字符串的自动转换，我们首先定义一个名为 [Show] 的类型类。 *)

Class Show A : Type :=
  {
    show : A -> string
  }.

(** [Show] 类型类可视为对「其值可转换为字符串的类型」的归类，即能定义类型为
    [A -> string] 的函数 [show] 的类型 [A]。

    我们可以通过给出一个 [Instance] 声明来【见证|Witness】该函数，从而宣告
    [bool] 属于此类： *)

#[export] Instance showBool : Show bool :=
  {
    show := fun b:bool => if b then "true" else "false"
  }.

(** 此处，[export] 编译指示通知 Rocq 在加载本模块时导出该实例。其他选项还包括
    [local]（从不导出实例）和 [global]（始终导出实例）。 *)

Compute (show true).

(** 其他类型同样可以配备 [Show] 实例，当然也包括我们新定义的类型。 *)

Inductive primary := Red | Green | Blue.

#[export] Instance showPrimary : Show primary :=
  {
    show :=
      fun c:primary =>
        match c with
        | Red => "Red"
        | Green => "Green"
        | Blue => "Blue"
        end
  }.

Compute (show Green).

(** [show] 函数有时被称为【重载|Overloaded】的，因为它可应用于多种类型的实参，
    且行为可能因实参类型不同而截然不同。 *)

(** 将自然数转换为字符串在概念上很相似，只是需要写一点代码： *)

Fixpoint string_of_nat_aux (time n : nat) (acc : string) : string :=
  let d := match n mod 10 with
           | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5"
           | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"
           end in
  let acc' := d ++ acc in
  match time with
    | 0 => acc'
    | S time' =>
      match n / 10 with
        | 0 => acc'
        | n' => string_of_nat_aux time' n' acc'
      end
  end.

Definition string_of_nat (n : nat) : string :=
  string_of_nat_aux n n "".

#[export] Instance showNat : Show nat :=
  {
    show := string_of_nat
  }.

Compute (show 42).

(** **** 练习： 1 star，标准 (showNatBool)

    为自然数和布尔值组成的二元组编写一个 [Show] 实例。 *)

(* 在这里填写

    [] *)

(** 接下来，可以像这样定义使用重载函数 [show] 的函数： *)

Definition showOne {A : Type} `{Show A} (a : A) : string :=
  "The value is " ++ show a.

Compute (showOne true).
Compute (showOne 42).

(** 形参 [`{Show A}] 是一个【类约束|Class Constraint】，声明函数 [showOne]
    仅预期应用于属于 [Show] 类的类型 [A]。

    具体而言，该约束可视为 [showOne] 的一个额外形参，用于提供 [A] 是 [Show]
    实例的【证据|Evidence】，本质上就是针对 [A] 的 [show] 函数，表达式
    [show a] 会隐式调用它。 *)

(** 更有趣的是，单个函数可以携带多个类约束： *)

Definition showTwo {A B : Type}
           `{Show A} `{Show B} (a : A) (b : B) : string :=
  "First is " ++ show a ++ " and second is " ++ show b.

Compute (showTwo true 42).
Compute (showTwo Red Green).

(** 在 [showTwo] 的函数体中，每次调用 [show] 时实参的类型决定了究竟调用哪个
    隐式提供的 [show] 函数（针对 [A] 还是 [B]）。 *)

(** **** 练习： 1 star，标准 (missingConstraint)

    若在 [showOne] 或 [showTwo] 的定义中遗漏类约束，会发生什么？试着删掉它们
    并观察结果。

    [] *)

(** 当然，[Show] 并非唯一有趣的类型类。在许多其他场景中，根据传入通用函数
    （如 [show]）的实参类型来选择（并构造）特定函数也非常有用。另一个典型例子
    是相等性检查器。 *)

(** 下面看另一个类型类的基本示例：描述支持（布尔）相等性测试的类型的类 [Eq]。 *)

Class Eq A :=
  {
    eqb: A -> A -> bool;
  }.

Notation "x =? y" := (eqb x y) (at level 70).

(** 以下是一些基本实例： *)

#[export] Instance eqBool : Eq bool :=
  {
    eqb := fun (b c : bool) =>
       match b, c with
         | true, true => true
         | true, false => false
         | false, true => false
         | false, false => true
       end
  }.

#[export] Instance eqNat : Eq nat :=
  {
    eqb := Nat.eqb
  }.

(** 此处需要澄清一个可能的困惑：既然 Rocq 的【命题式|Propositional】相等性
    （[x = y]）已经完全通用，为何还要为布尔相等性定义类型类？答案在于，无论
    两个值 [x] 和 [y] 是何类型，【断言】它们相等总是有意义的，但我们无法为
    任意类型编写【可判定|Decidable】的相等性【检查器】。特别是像 [nat->nat]
    这类函数类型上的相等性是【不可判定|Undecidable】的。 *)

(** **** 练习： 3 stars，标准，可选 (boolArrowBool)

    对于某些函数类型（例如 [bool->bool]），检查相等性完全合理。请为该类型编写
    一个 [Eq] 实例。 *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 参数化实例：由旧类型类构造新类型类 *)

(** 二元组的 [Show] 实例该如何编写呢？ *)

(** 由于二元组可以由任意类型组成，我们希望用两个类型来参数化该 [Show] 实例。
    此外，还需要约束这两个类型本身都是 [Show] 的实例。 *)

#[export] Instance showPair {A B : Type} `{Show A} `{Show B} : Show (A * B) :=
  {
    show p :=
      let (a,b) := p in
        "(" ++ show a ++ "," ++  show b ++ ")"
  }.

Compute (show (true,42)).

(** 类似地，以下是二元组的 [Eq] 实例…… *)

#[export] Instance eqPair {A B : Type} `{Eq A} `{Eq B} : Eq (A * B) :=
  {
    eqb p1 p2 :=
      let (p1a,p1b) := p1 in
      let (p2a,p2b) := p2 in
      andb (p1a =? p2a) (p1b =? p2b)
  }.

(** ……以下是列表的 [Show] 实例： *)

Fixpoint showListAux {A : Type} (s : A -> string) (l : list A) : string :=
  match l with
    | nil => ""
    | cons h nil => s h
    | cons h t => append (append (s h) ", ") (showListAux s t)
  end.

#[export] Instance showList {A : Type} `{Show A} : Show (list A) :=
  {
    show l := append "[" (append (showListAux show l) "]")
  }.

(** **** 练习： 3 stars，标准 (eqEx)

    为列表编写 [Eq] 实例，并为 [option] 类型构造子编写 [Show] 和 [Eq] 实例。 *)

(* 在这里填写

    [] *)

(** **** 练习： 3 stars，标准，可选 (boolArrowA)

    泛化你在 [boolArrowBool] 习题中的解法，为任意形如 [bool->A] 的类型（其中
    [A] 本身是 [Eq] 类型）构造相等性实例，并展示它适用于 [bool->bool->nat]。 *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 类层次结构 *)

(** 我们常希望将类型类组织成层次结构。例如，可能需要一个表示「有序类型」的
    类型类 [Ord]，同时支持相等性比较和小于等于比较运算符。 *)

(** 一种可行（但糟糕）的做法是定义一个包含两个关联函数的新类： *)

Class OrdBad A :=
  {
    eqbad : A -> A -> bool;
    lebad : A -> A -> bool
  }.

(** 这种做法之所以糟糕，是因为若要在有序值上测试相等性，现在不得不使用一个
    新的相等性运算符（[eqbad]）。 *)

Definition lt {A: Type} `{Eq A} `{OrdBad A} (x y : A) : bool :=
  andb (lebad x y) (negb (eqbad x y)).

(** 更好的做法是以一个 [Eq] 类约束来参数化 [Ord] 的定义： *)

Class Ord A `{Eq A} : Type :=
  {
    le : A -> A -> bool
  }.

Notation "x <=? y" := (le x y) (at level 70).

Check Ord.

(** （旧类 [Eq] 有时被称为 [Ord] 的【超类|Superclass】，但同样，这一术语可能
    令人困惑：请尽量避免与面向对象编程做类比！） *)

(** 定义 [Ord] 实例时，只需实现 [le] 操作即可。 *)

#[export] Instance natOrd : Ord nat :=
  {
    le := Nat.leb
  }.

(** 预期以 [Ord] 实例进行实例化的函数现在带有两个类约束：一个见证其具备关联的
    [eqb] 操作，另一个见证其具备 [le] 操作。 *)

Definition max {A: Type} `{Eq A} `{Ord A} (x y : A) : A :=
  if le x y then y else x.

(** **** 练习： 1 star，标准 (missingConstraintAgain)

    若在 [max] 的定义中省略 [Ord] 类约束，Rocq 会提示什么？若省略 [Eq] 类约束
    又会怎样？

    [] *)

(** **** 练习： 3 stars，标准 (ordMisc)

    为 option 和二元组定义 [Ord] 实例。 *)

(* 在这里填写

    [] *)

(** **** 练习： 3 stars，标准 (ordList)

    再多做一点练习：为列表定义 [Ord] 实例。 *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 工作原理 *)

(** Rocq 中的类型类是强大的工具，但 Rocq 逻辑的强表达力使得实现类似 Haskell
    「重叠实例」检测器那样的【合理性检查|Sanity Check】变得十分困难。

    因此，若要高效使用 Rocq 类型类，并在出错时定位原因，就必须清楚理解其底层
    机制。 *)

(* ================================================================= *)
(** ** 隐式泛化 *)

(** 首先要理解的，是类、实例以及使用类型类的函数声明中「反引号」记法的确切
    含义。这实际上是一种相当通用的机制，称为【隐式泛化|Implicit Generalization】，
    最初是为支持类型类而加入 Rocq，但在其他地方也能发挥良好作用。

    其基本思想是：在标有 [`] 的绑定中提及的未绑定变量，会自动在该绑定之前被
    绑定。 *)

(** 要为特定变量（比如 [A]）启用此行为，需先声明 [A] 可隐式泛化： *)

Generalizable Variables A.

(** 默认情况下，Rocq 只会隐式泛化以这种方式声明的变量，以免拼写错误引发令人
    困惑的行为。虽然也存在 [Generalize Variables All] 命令，但最好不要使用！ *)

(** 现在，例如，我们可以省略开头的 [A] 绑定，从而简化 [showOne] 函数的声明。 *)

Definition showOne1 `{Show A} (a : A) : string :=
  "The value is " ++ show a.

(** Rocq 会注意到 [`{...}] 中出现的 [A] 未被绑定，并自动插入我们此前显式编写
    的绑定。 *)

Print showOne1.
(* ==>
    showOne1 =
      fun (A : Type) (H : Show A) (a : A) => "The value is " ++ show a
           : forall A : Type, Show A -> A -> string

    Arguments A, H are implicit and maximally inserted
*)

(** 最后一行「implicit and maximally inserted」注解表示，自动插入的绑定如同用
    [{...}] 而非 [(...)] 书写一样。其中「implicit」表示类型实参 [A] 与 [Show]
    见证 [H] 通常保持隐式：每当我们书写 [showOne1] 时，Rocq 会自动插入两个
    【归一变量|Unification Variable】作为前两个实参。使用 [@] 可以禁用这种
    自动插入，因此单独出现的 [showOne1] 等价于 [@showOne1 _ _]。而「maximally
    inserted」表示，即便后面没有显式实参，这些隐式实参也会自动插入。 *)

(** 事实上，就连 [`{Show A}] 这一形式也隐藏了一处隐式泛化：[Show] 约束本身的
    绑定名。有时你会见到类约束写得更显式，例如…… *)

Definition showOne2 `{_ : Show A} (a : A) : string :=
  "The value is " ++ show a.

(** ……甚至像这样： *)

Definition showOne3 `{H : Show A} (a : A) : string :=
  "The value is " ++ show a.

(** 后一种形式的优点在于它提供了一个名字，可在函数体中显式引用传入的 [Show A]
    证据。当情况变得复杂，希望把代码写得更显式以便理解和控制执行过程时，这会
    非常有用。 *)

(** 我们甚至可以更进一步，彻底省略 [A] 而不改变语义（不过同样，这可能弊大于利，
    更容易造成混淆）： *)

Definition showOne4 `{Show} a : string :=
  "The value is " ++ show a.

(** 若让 Rocq 打印通常隐藏的隐式参数，就能看到这些定义在内部完全相同。 *)

Set Printing Implicit.
Print showOne.
Print showOne1.
Print showOne2.
Print showOne3.
Print showOne4.
(* ==>
    showOne =
        fun (A : Type) (H : Show A) (a : A) =>
          "The value is " ++ @show A H a
      : forall A : Type, Show A -> A -> string
*)
Unset Printing Implicit.

(** 至此的示例展示了隐式泛化的工作方式，但你可能尚未信服它节省的击键量
    足以抵消在 Rocq 中引入如此精巧机制的代价。真正令人信服的场景出现在将类
    组织成层次结构之时。例如，以下是 [max] 函数的另一种定义： *)

Definition max1 `{Ord A} (x y : A) :=
  if le x y then y else x.

(** 若完整打印 [max1] 的细节，可以看到 [`{Ord A}] 触发的隐式泛化不仅促使 Rocq
    补全了 [A] 的绑定，还补全了 [H] 的绑定；Rocq 看出 [H] 的类型必为 [Eq A]，
    因为它作为第二个实参传给了 [Ord]。（为什么这里 [Ord] 接收了两个实参，而非
    我们写下的单个实参 [A]？因为 [Ord] 的实参是极大插入的！） *)

Set Printing Implicit.
Print max1.
(* ==>
     max1 =
       fun (A : Type) (H : Eq A) (H0 : @Ord A H) (x y : A) =>
         if @le A H H0 x y then y else x

   : forall (A : Type) (H : Eq A),
       @Ord A H -> A -> A -> A
*)

Check Ord.
(* ==> Ord : forall A : Type, Eq A -> Type *)

Unset Printing Implicit.

(** 为求完整，再补充关于隐式泛化的最后两点。第一，它可用于完全不涉及类型类的
    场合。例如，我们可以按照常见的非形式化习惯（默认对自由变量隐式全称量化），
    用它书写含自由变量的量化命题。 *)

Generalizable Variables x y.

Lemma commutativity_property : `{x + y = y + x}.
Proof. intros. lia. Qed.

Check commutativity_property.

(** 前面的示例都展示了隐式泛化用于补全 [forall] 绑定。在合理的情况下，它也会
    创建 [fun] 绑定： *)

Definition implicit_fun := `{x + y}.

(** 然而，用这种方式定义函数并不自然。特别是，所有实参都是隐式且极大插入的
    （打印其定义即可看到）…… *)

Print implicit_fun.

(** ……因此实际应用该函数时需要使用 [@]： *)

(* Compute (implicit_fun 2 3). *)
(* ==>
    Error: Illegal application (Non-functional construction):
    The expression "implicit_fun" of type "nat"
    cannot be applied to the term
     "2" : "nat"
*)

Compute (@implicit_fun 2 3).

(** 若使用圆括号而非花括号书写 [`(...)]，Rocq 仍会执行相同的隐式泛化步骤，
    但【不会】把插入的绑定本身标记为隐式。 *)

Definition implicit_fun1 := `(x + y).
Print implicit_fun1.
Compute (implicit_fun1 2 3).

(* ================================================================= *)
(** ** 记录体即积类型 *)

(** 尽管记录体并非 Rocq 核心的一部分，Rocq 仍为定义和使用【记录体|Record】提供
    了简洁的【语法糖|Syntactic Sugar】。 *)

(** 【记录类型|Record Type】必须先声明再使用。例如： *)

Record Point :=
  Build_Point
    {
      px : nat;
      py : nat
    }.

(** 在内部，该声明会被去糖为一个单构造子的归纳类型，大致如下：

    Inductive Point : Set :=
      | Build_Point : nat -> nat -> Point.
*)

(** 若愿意，可以直接应用 [Build_Point] 构造子来构造该类型的元素。
*)

Check (Build_Point 2 4).

(** 或者使用更熟悉的记录体语法，允许指定字段名并按任意顺序书写： *)

Check {| px := 2; py := 4 |}.
Check {| py := 4; px := 2 |}.

(** 我们也可以用常见的「点号记法」（具体语法略显笨拙）访问记录体的字段： *)

Definition r : Point := {| px := 2; py := 4 |}.

Compute (r.(px) + r.(py)).

(** 记录体声明也可以是参数化的： *)

Record LabeledPoint (A : Type) :=
  Build_LabeledPoint
    {
      lx    : nat;
      ly    : nat;
      label : A
    }.

(** （注意字段名必须互不相同。任何给定字段名只能属于一个记录类型，这极大简化
    了【类型推导|Type Inference】！） *)

Check {| lx:=2; ly:=4; label:="hello" |}.
(* ==>
     {| lx := 2; ly := 4; label := "hello" |}
        : LabeledPoint string
*)

(** **** 练习： 1 star，标准 (rcdParens)

    注意 [LabeledPoint] 定义中的形参 [A] 用圆括号而非花括号绑定。为什么这样
    选择更好？

    [] *)

(* ================================================================= *)
(** ** 类型类即记录体 *)

(** 进而，类型类与实例本质上只是记录类型与【记录体值|Record Value】的语法糖
    （再辅以一点魔法，在类型检查期间利用证明搜索填入合适实例，下文将详述）。

    在内部，类型类声明会被【详译|Elaborate】为参数化的 [Record] 声明： *)

Set Printing All.
Print Show.
(* ==>
    Record Show (A : Type) : Type :=
      Build_Show
        { show : A -> string }
*)
Unset Printing All.
(** （若亲自运行 [Print] 命令，会发现 [Show] 实际显示为 [Variant]；这是 Rocq
    对单字段记录体的称呼。） *)

(** 类似地，[Instance] 声明会变成记录体值： *)

Print showNat.
(* ==>
    showNat = {| show := string_of_nat |}
       : Show nat
*)

(** 注意记录体值的语法与 [Instance] 声明略有不同。记录体值使用花括号加竖线作
    定界符，而此处的 [Instance] 声明仅使用花括号。（准确地说，[Instance] 声明
    其实两种花括号形式都允许，且大多数情况下都能正常工作；不过仅用花括号时，
    类型推导有时表现得稍好一些。） *)

(** 类似地，像 [show] 这样的重载函数实际上只是记录体的【投影|Projection】，
    而投影又只是从单构造子 [Inductive] 类型中选取特定实参的函数。 *)

Set Printing All.
Print show.
(* ==>
    show =
      fun (A : Type) (Show0 : Show A) =>
        match Show0 with
          | Build_Show _ show => show
        end
   : forall (A : Type), Show A -> A -> string

   Arguments A, Show are implicit and maximally inserted  *)
Unset Printing All.

(* ================================================================= *)
(** ** 推导实例 *)

(** 至此我们见到的所有机制都只是相当简单的语法糖和绑定处理。类型类真正
    的「独门秘技」，是在类型检查期间自动推导（乃至构造！）合适实例的方式。 *)

(** 例如，若我们写下 [show 42]，实际得到的是 [@show nat showNat 42]： *)

Definition eg42 := show 42.

Set Printing Implicit.
Print eg42.
Unset Printing Implicit.

(** 这是如何实现的呢？ *)

(** 首先，由于 [show] 的实参被标记为隐式，我们键入的表达式会自动展开为
    [@show _ _ 42]。第一个 [_] 显然应替换为 [nat]，但第二个呢？

    通过常规类型推导，Rocq 知道要使整个表达式良型，[@show] 的第二个实参必须
    是类型为 [Show nat] 的值。它会借助 [eauto] 【证明搜索|Proof Search】过程的
    一个变体，查询名为 [typeclass_instances] 的【提示数据库|Hint Database】，
    尝试找到或构造这样一个值。 *)

(** **** 练习： 1 star，标准 (HintDb)

    取消注释并执行以下命令。在输出中搜索「For Show」，查看 [showNat] 和
    [showPair] 对应的条目。 *)

(* Print HintDb typeclass_instances.

    [] *)

(** 发出 [Set Typeclasses Debug] 命令，即可观察实例推导过程中发生了什么。 *)

Set Typeclasses Debug.
Check (show 42).
(* ==>
     Debug: 1: looking for (Show nat) without backtracking
     Debug: 1.1: exact showNat on (Show nat), 0 subgoal(s)
*)

(** 在这个简单示例中，因为 [showNat] 就在提示数据库中，证明搜索立刻成功。
    在更有趣的情况下，证明搜索需要同时利用提示数据库中的函数和常量，尝试组装
    出合适类型的【表达式】。（这非常类似于将证明搜索用作策略，通过组合环境中
    的定理来自动组装复合证明。） *)

Check (show (true,42)).
(* ==>
     Debug: 1: looking for (Show (bool * nat)) without backtracking
     Debug: 1.1: simple apply @showPair on (Show (bool * nat)), 2 subgoal(s)
     Debug: 1.1.3 : (Show bool)
     Debug: 1.1.3: looking for (Show bool) without backtracking
     Debug: 1.1.3.1: exact showBool on (Show bool), 0 subgoal(s)
     Debug: 1.1.3 : (Show nat)
     Debug: 1.1.3: looking for (Show nat) without backtracking
     Debug: 1.1.3.1: exact showNat on (Show nat), 0 subgoal(s)      *)

Unset Typeclasses Debug.

(** 在第二行中，搜索过程决定尝试应用 [showPair]，经过一点归一之后，它进而
    需要找到 [Show nat] 和 [Show bool] 的实例，两者均像之前一样立刻成功。 *)

(** 总结如下，整个过程包含以下几个步骤：

    show 42
       ===>   { Implicit arguments }
    @show _ _ 42
       ===>   { Typing }
    @show (?A : Type) (?Show0 : Show ?A) 42
       ===>   { Unification }
    @show nat (?Show0 : Show nat) 42
       ===>   { Proof search for Show Nat returns showNat }
    @show nat showNat 42
*)

(* ################################################################# *)
(** * 类型类与证明 *)

(** 由于 Rocq 中的程序和证明本质上由相同材料构成，类型类机制可以平滑地推广到
    类成员不仅包含数据和函数、还包含证明的情形。

    这是一个宏大的主题，超出了基础教程的范围，但我们不妨先快速浏览其中几项
    内容。 *)

(* ================================================================= *)
(** ** 命题式类型类成员 *)

(** [Eq] 类型类定义了一个重载函数，用于测试某类型中两个元素是否相等。我们可以
    将其扩展为一个子类，并附带该相等性测试器正确性的证明，即每当它返回 [true]
    时，两值在命题意义下确实相等（反之亦然）。
*)

Class EqDec (A : Type) {H : Eq A} :=
  {
    eqb_eq : forall x y, x =? y = true <-> x = y
  }.

(** 现在，要构造 [EqDec] 的实例，必须提供相应的证明。 *)

#[export] Instance eqdecNat : EqDec nat :=
  {
    eqb_eq := Nat.eqb_eq
  }.

(** 若环境中恰好没有现成的证明，可直接省略它。Rocq 将进入证明模式，请用户使用
    策略为字段构造居住项。 *)

#[export] Instance eqdecBool' : EqDec bool.
Proof.
  constructor.
  intros x y. destruct x; destruct y; simpl; unfold iff; auto.
Defined.

(** 只要类型类包含命题式成员，我们就能在涉及该类型类的证明中使用这些成员。 *)

(** 例如，下面给出一个简短（略显刻意）的示例，证明一条对 [EqDec] 类中
    任意值都成立的性质…… *)

Lemma eqb_fact `{EqDec A} : forall (x y z : A),
  x =? y = true -> y =? z = true -> x = z.
Proof.
  intros x y z Exy Eyz.
  rewrite eqb_eq in Exy.
  rewrite eqb_eq in Eyz.
  subst. reflexivity. Qed.

(** 关于如何（以及不应如何）在 Rocq 中利用类型类支持大规模证明，还有许多可谈
    之处。请参阅文末的推荐阅读材料。 *)

(* ================================================================= *)
(** ** 子结构 *)

(** 自然地，也可以将类型类实例作为其他类型类的成员，这称为
    【子结构|Substructure】。以下是改编自 Rocq 参考手册的示例。 *)

From Stdlib Require Import Relations.Relation_Definitions.

Class Reflexive (A : Type) (R : relation A) :=
  {
    reflexivity : forall x, R x x
  }.

Class Transitive (A : Type) (R : relation A) :=
  {
    transitivity : forall x y z, R x y -> R y z -> R x z
  }.

Generalizable Variables z w R.

Lemma trans3 : forall `{Transitive A R},
    `{R x y -> R y z -> R z w -> R x w}.
Proof.
  intros.
  apply (transitivity x z w). apply (transitivity x y z).
  assumption. assumption. assumption. Defined.

Class PreOrder (A : Type) (R : relation A) :=
  { PreOrder_Reflexive :: Reflexive A R ;
    PreOrder_Transitive :: Transitive A R }.

(** 语法 [:>]（此处写作 [::]）表明每个 [PreOrder] 都可视为一个 [Reflexive]
    且 [Transitive] 的关系，因此每当需要自反关系时，都可以直接用预序代替。 *)

Lemma trans3_pre : forall `{PreOrder A R},
    `{R x y -> R y z -> R z w -> R x w}.
Proof. intros. eapply trans3; eassumption. Defined.

(* ################################################################# *)
(** * 一些实用的类型类 *)

(* ================================================================= *)
(** ** [Dec] *)

(** [ssreflect] 库对命题 [P] 可判定的定义如下…… *)

Require Import ssreflect ssrbool.

Print decidable.
(* ==>
     decidable = fun P : Prop => {P} + {~ P}
*)

(** ……其中 [{P} + {~ P}] 是 [P] 与 [~P] 的「带信息析取」。 *)

(** 很容易将其封装为一个表示「可判定命题」的类型类： *)

Class Dec (P : Prop) : Type :=
  {
    dec : decidable P
  }.

(** 现在我们可以创建实例，编码各类命题的可判定性信息。例如，只要 [x] 和 [y]
    属于具有 [EqDec] 实例的类型，命题 [x = y]（对任意具体的 [x] 和 [y]）便是
    可判定的。 *)

#[export] Instance EqDec__Dec {A} `{H : EqDec A} (x y : A) : Dec (x = y).
Proof.
  constructor.
  unfold decidable.
  destruct (x =? y) eqn:E.
  - left. rewrite <- eqb_eq. assumption.
  - right. intros C. rewrite <- eqb_eq in C. rewrite E in C. inversion C.
Defined.

(** 类似地，我们也可以通过合取等逻辑运算符来提升可判定性： *)

#[export] Instance Dec_conj {P Q} {H : Dec P} {I : Dec Q} : Dec (P /\ Q).
Proof.
  constructor. unfold decidable.
  destruct H as [D]; destruct D;
    destruct I as [D]; destruct D; auto;
      right; intro; destruct H; contradiction.
Defined.

(** **** 练习： 3 stars，标准 (dec_neg_disj)

    给出实例声明，证明若 [P] 和 [Q] 为可判定命题，则 [~P] 和 [P\/Q] 亦然。 *)

(* 在这里填写

    [] *)

(** **** 练习： 4 stars，标准 (Dec_All)

    以下函数将列表转换为一个命题，断言该列表的每个元素都满足命题 [P]： *)

Fixpoint All {T : Type} (P : T -> Prop) (l : list T) : Prop :=
  match l with
  | [] => True
  | x :: l' => P x /\ All P l'
  end.

(** 假定对每个 [a]，[P a] 都是可判定的，为 [All P l] 创建一个 [Dec] 实例。 *)

(* 在这里填写

    [] *)

(** 这样做的一大好处在于，只要处理的是可判定命题，就能轻松地在布尔世界与命题
    世界之间来回切换。

    特别地，我们可以定义记法 [P?]，将可判定命题 [P] 转换为布尔表达式。 *)

Notation "P '?'" :=
  (match (@dec P _) with
   | left _ => true
   | right _ => false
   end)
  (at level 100).

(** 现在我们不必记住诸如数字相等性测试叫 [eqb] 这类细节，因为不必再写成…… *)

Definition silly_fun1 (x y z : nat) :=
  if andb (x =? y) (andb (y =? z) (x =? z))
  then "all equal"
  else "not all equal".

(** ……而是可以直接写成： *)

Definition silly_fun2 (x y z : nat) :=
  if (x = y /\ y = z /\ x = z)?
  then "all equal"
  else "not all equal".

(* ================================================================= *)
(** ** [Monad] *)

(** 在 Haskell 中，类型类用得最为频繁的场合之一便是 [Monad] 类型类，尤其是
    与 Haskell 中用于单子式操作的「[do] 记法」配合使用时。

    【单子|Monad】是一种极其强大的工具：当计算可视为在产出结果的同时伴随某种
    「效应」时，单子能在广泛场景下组织并简化代码。可能的效应包括：
       - 输入/输出
       - 状态变更
       - 失败
       - 非确定性
       - 随机性
       - 等等 *)

(** 网上有许多关于 Haskell 单子式编程的优秀教程。从未接触过单子的读者不妨先
    参考其中一篇，以充分理解此处的示例。 *)

(** 在 Rocq 中，单子同样被广泛使用；然而，类型类是较晚才加入 Rocq 的特性，
    再加上 Rocq 的 [Notation] 扩展机制允许用户针对适用单子风格的特定场景
    自定义 [do] 记法的变体，这导致单子的定义五花八门：大多数较早的项目直接
    定义自己的单子与单子记法（有时基于类型类，往往并非如此），而较新的项目则
    选用若干通用单子库之一。截至 2017 年夏，我们最青睐的是 Gregory Malecha
    的 [ext-lib] 包中的单子类型类：

    {https://github.com/coq-community/coq-ext-lib/blob/master/theories/Structures/Monad.v}

    安装 [ext-lib] 包（例如通过 OPAM）后，便可这样编写： *)

Require Export ExtLib.Structures.Monads.
Export MonadNotation.
Open Scope monad_scope.

(** 该库提供的主要定义是如下类型类：

    Class Monad (M : Type -> Type) : Type :=
       {
         ret : forall {T : Type}, T -> M T ;
         bind : forall {T U : Type}, M T -> (T -> M U) -> M U
       }.
*)
(** 也就是说，若能为类型族 [M] 定义符合相应类型的函数 [ret] 与 [bind]，则 [M]
    就是 [Monad] 类的一个实例。

    （若用 [Print] 查看实际定义，你会看到更复杂的内容，涉及
    [Polymorphic Record ...] 之类。其中 [Polymorphic] 指的是 Rocq 的
    【宇宙多态|Universe Polymorphism】，此处无需深究。） *)

(** 例如，我们可以这样为 [option] 定义一个单子实例： *)

#[export] Instance optionMonad : Monad option :=
  {
    ret T x :=
      Some x ;
    bind T U m f :=
      match m with
        None => None
      | Some x => f x
      end
  }.

(** [Monad] 库带来的另一项便利是轻量的 [bind] 记法：不必写成

      bind m1 (fun x => m2),

    而是可以写作

      x <- m1 ;; m2.

    或者，若 [m2] 中不需要用到 [m1] 的结果，则不必写成

      bind m1 (fun _ => m2),

    而是可以写作

      m1 ;; m2.
*)

(** 这使我们能非常紧凑地编写涉及「[option] 管道拼接」的函数。

    例如，假设我们有一个查找列表第 [n] 个元素的函数，若列表元素少于 [n] 个则
    返回 [None]。 *)

Fixpoint nth_opt {A : Type} (n : nat) (l : list A) : option A :=
  match l with
    [] => None
  | h::t => if n =? 0 then Some h else nth_opt (n-1) t
  end.

(** 我们可以这样编写一个计算列表前三个元素之和的函数（若列表过短则返回
    [None]）： *)

Definition sum3 (l : list nat) : option nat :=
  x0 <- nth_opt 0 l ;;
  x1 <- nth_opt 1 l ;;
  x2 <- nth_opt 2 l ;;
  ret (x0 + x1 + x2).

(** 单子编程的最后一项便利是一组将普通值上的函数【提升|Lift】为单子计算上函数
    的运算符。[ExtLib] 定义了三个，分别用于一元、二元和三元函数。它们的定义
    （略作简化）如下： *)

Definition liftM
            {m : Type -> Type}
            {M : Monad m}
            {T U : Type} (f : T -> U)
          : m T -> m U :=
  fun x => bind x (fun x => ret (f x)).

Definition liftM2
            {m : Type -> Type}
            {M : Monad m}
            {T U V : Type} (f : T -> U -> V)
          : m T -> m U -> m V :=
    fun x y => bind x (fun x => liftM (f x) y).

Definition liftM3
            {m : Type -> Type}
            {M : Monad m}
            {T U V W : Type} (f : T -> U -> V -> W)
          : m T -> m U -> m V -> m W :=
    fun x y z => bind x (fun x => liftM2 (f x) y z).

(** 例如，假设有两个 [option nat] 值，希望计算它们的和（若其中一个为 [None]，
    则返回 [None]）。与其写成这样…… *)

Definition sum3opt (n1 n2 : option nat) :=
  x1 <- n1 ;;
  x2 <- n2 ;;
  ret (x1 + x2).

(** ……不如使用 [liftM2] 写得更紧凑： *)

Definition sum3opt' (n1 n2 : option nat) :=
  liftM2 plus n1 n2.

(** [ext-lib] GitHub 仓库的 [/examples] 目录
    （{https://github.com/coq-community/coq-ext-lib/blob/master/}）包含更多在
    Rocq 中使用单子的示例。 *)

(* ================================================================= *)
(** ** 其他类型类 *)

(** Rocq 标准库中有两个广受欢迎的类型类：[Equivalence]（及相关的 [Reflexive]、
    [Transitive] 等类）和 [Proper]。Castéran 与 Sozeau 所著的
    《A Gentle Introduction to Type Classes and Relations in Coq》后半部分对它们
    有详细介绍：
    {https://www.labri.fr/perso/casteran/CoqArt/TypeClassesTut/typeclassestut.pdf}。

    Bas Spitters 与 Eelis van der Weegen 的论文
    《Type Classes for Mathematics in Type Theory》则介绍了规模大得多的、用于
    形式化数学的类型类集合：{https://arxiv.org/pdf/1102.1323.pdf}。
*)

(* ################################################################# *)
(** * 控制实例化 *)

(* ================================================================= *)
(** ** 「默认化」 *)

(** 重载运算符 [eqb] 的类型…… *)

Check @eqb.
(* ==>
     @eqb : forall A : Type, Eq A -> A -> A -> bool    *)

(** ……表明它适用于任何 [Eq] 类型。自然地，我们可以将其用于如下定义…… *)

Definition foo x := if x =? x then "Of course" else "Impossible".

(** ……然后把 [foo] 应用于任何 [Eq] 类型的实参。

    对吧？ *)

Fail Check (foo true).
(* ==>
     The command has indeed failed with message:
     The term "true" has type "bool" while it is expected
       to have type "bool -> bool". *)

(** 咦？！ *)

(** 实际发生的情况如下：
      - 定义 [foo] 时未指定 [x] 的类型，因此 Rocq 填入了一个归一变量
        （即「evar」）[?A]。
      - 对表达式 [eqb x] 进行类型检查时，类型类实例机制被要求搜索一个类型正确的
        [Eq] 实例，即类型为 [Eq ?A] 的表达式。
      - 这场搜索立刻成功了，因为它尝试的第一个候选就恰好奏效；该候选碰巧是常量
        [eqBoolBool : Eq (bool->bool)]。在此过程中，[?A] 被实例化为
        [bool->bool]。
      - 因此，为 [foo] 计算出的类型成了 [(bool->bool)->(bool->bool)->bool]
        （即参数为 [bool->bool] 而返回 [string]）。

    这里的教训是：向实例搜索引擎提出的【确切】问题至关重要。 *)

(** **** 练习： 1 star，标准 (debugDefaulting)

    执行 [Set Typeclasses Debug] 并验证实际发生的过程确实如此。

    [] *)

(* ================================================================= *)
(** ** 操作提示数据库 *)

(** Rocq 类型类与 Haskell 类型类最显著的区别之一，在于 Rocq 缺乏对
    【重叠实例|Overlapping Instances】的自动检查。

    也就是说，以两种不同方式将同一类型定义为同一个类的实例在 Rocq 中完全合法。 *)

Inductive baz := Baz : nat -> baz.

#[export] Instance baz1 : Show baz :=
  {
    show b :=
      match b with
        Baz n => "Baz: " ++ show n
      end
  }.

#[export] Instance baz2 : Show baz :=
  {
    show b :=
      match b with
        Baz n => "[" ++ show n ++ " is a Baz]"
      end
  }.

Compute (show (Baz 42)).
(* ==>
     = "[42 is a Baz]"
     : string   *)

(** 一旦出现这种情况，实例搜索过程先找到哪个实例就难以预测；此处恰好选中了
    第二个。Rocq 之所以不做重叠实例检查，是因为其类型系统比 Haskell 复杂得多，
    以至于在一般情况下判定两个给定实例是否重叠非常困难。

    令人遗憾的是，在更复杂的场景下，何时存在重叠实例往往并不显而易见。 *)

(** 处理重叠实例的方法之一，是通过显式添加和移除特定实例来「整理」提示数据库。

    要移除条目，可使用 [Remove Hints]。同样，[local]、[global] 和 [export]
    编译指示均适用： *)

#[export] Remove Hints baz1 baz2 : typeclass_instances.

(** 若要重新添加它们（或添加任何类型符合实例要求、即类型末尾为已应用类型类，
    但并非由 [Instance] 声明创建的常量），可使用 [Existing Instance]： *)

#[export] Existing Instance baz1.
Compute (show (Baz 42)).
(* ==>
     = "Baz: 42"
     : string    *)

#[export] Remove Hints baz1 : typeclass_instances.

(** 控制证明搜索选用哪个实例的另一种方式，是为重叠实例分配【优先级|Priority】： *)

#[export] Instance baz3 : Show baz | 2 :=
  {
    show b :=
      match b with
        Baz n => "Use me first!  " ++ show n
      end
  }.

#[export] Instance baz4 : Show baz | 3 :=
  {
    show b :=
      match b with
        Baz n => "Use me second!  " ++ show n
      end
  }.

Compute (show (Baz 42)).
(* ==>
     = "Use me first!  42"
     : string  *)

(** 0 是最高优先级。

    若未指定优先级，则默认为该实例的绑定数量。（这意味着更具体、多态性更低的
    实例会优先于较不具体的实例被选中。） *)

(** [Existing Instance] 声明同样可以显式指定优先级。 *)

#[export] Existing Instance baz1 | 0.
Compute (show (Baz 42)).
(* ==>
     = "Baz: 42"
     : string    *)

(* ################################################################# *)
(** * 调试 *)

(* ================================================================= *)
(** ** 实例化失败 *)

(** 使用类型类（尤其是同时使用多个类型类）的一大缺点在于，错误信息可能令人费解。

    以下先看几个相对简单的例子。 *)

Inductive bar :=
  Bar : nat -> bar.

Fail Definition eqBar :=
  (Bar 42) =? (Bar 43).

(* ===>
    The command has indeed failed with message:
    Unable to satisfy the following constraints:
       ?Eq : "Eq bar"  *)

Fail Definition ordBarList :=
  le [Bar 42] [Bar 43].

(* ===>
    The command has indeed failed with message:
    Unable to satisfy the following constraints:
      ?H : "Eq (list bar)"
      ?Ord : "Ord (list bar)" *)

(** 在这些例子里，问题一目了然，只需定义一个新实例即可修复。但在更复杂的场景
    下，定位问题可能棘手得多。 *)

(** 以下几个简单技巧往往大有帮助：
      - 执行 [Set Printing Implicit]，然后用 [Check] 和 [Print] 检查报错表达式
        中各项的类型。
      - 添加一些 [@] 注解，显式填入部分本应自动实例化的实参，以核对你对它们
        预期实例化结果的理解。
      - 使用 [Set Typeclasses Debug.] 开启实例搜索跟踪。 *)

(** [Set Typeclasses Debug] 命令还有一个能打印更多信息的变体：
    [Set Typeclasses Debug Verbosity 2.]。仅写 [Set Typeclasses Debug] 等价于
    [Set Typeclasses Debug Verbosity 1.]。 *)

(** 另一处常见的错误信息困惑来源，是忘记书写反引号 [`]。例如： *)

Fail Definition max {A: Type} {Ord A} (x y : A) : A :=
  if le x y then y else x.
(* ===>
     The command has indeed failed with message:
     Unable to satisfy the following constraints:
     UNDEFINED EVARS:
      ?X354==[A |- Type] (type of Ord) {?T}
      ?X357==[A0 Ord A x y |- Eq A] (parameter H of @le) {?H}
      ?X358==[A0 Ord A x y |- Ord A] (parameter Ord of @le) {?Ord}  *)

(** 此处出现 [UNDEFINED EVARS]，是因为本应由隐式泛化自动插入的绑定缺失了。 *)

(* ================================================================= *)
(** ** 非终止 *)

(** 类型类实例化出错还有一种更恼人的情况：直接发散。下面用一个小例子说明这如何
    发生。 *)

(** 声明一个涉及两个类型形参 [A] 和 [B] 的类型类，比如一个可由从 [A] 到 [B]
    的任意函数居住的简单类型类： *)

Class MyMap (A B : Type) : Type :=
  {
    mymap : A -> B
  }.

(** 声明从 [bool] 到 [nat] 的实例…… *)

#[export] Instance MyMap1 : MyMap bool nat :=
  {
    mymap b := if b then 0 else 42
  }.

(** ……以及从 [nat] 到 [string] 的实例： *)

#[export] Instance MyMap2 : MyMap nat string :=
  {
    mymap := fun n : nat =>
      if le n 20 then "Pretty small" else "Pretty big"
  }.

Definition e1 := mymap true.
Compute e1.

Definition e2 := mymap 42.
Compute e2.

(** 注意，这两个实例并不能自动把我们从 [bool] 带到 [string]： *)

Fail Definition e3 : string := mymap false.

(** 我们可以尝试通过定义一个通用实例来修复这一点，将从 [A] 到 [B] 的实例与从
    [B] 到 [C] 的实例组合起来： *)

#[export] Instance MyMap_trans {A B C : Type} `{MyMap A B} `{MyMap B C} : MyMap A C :=
  { mymap a := mymap (mymap a) }.

(** 这样确实能自动实现从 [bool] 到 [string] 的转换： *)

Definition e3 : string := mymap false.
Compute e3.

(** 然而，尽管这个例子看似奏效，我们其实已身处险境：若碰巧请求一个不存在的
    实例，搜索过程就会发散。 *)

(*
Definition e4 : list nat := mymap false.
*)

(** **** 练习： 1 star，标准 (nonterm)

    搜索究竟为何会发散？开启类型类调试，取消上面 [Definition] 的注释，观察打印
    的内容。（你可能更愿意在命令行而非 IDE 中执行，以便更容易终止进程。） *)

(* ################################################################# *)
(** * 替代性结构化机制 *)

(** 类型类只是在 Coq 中组织大型开发的若干机制之一。其他机制还包括：
      - 【典范结构|Canonical Structure】
      - 裸【依值记录体|Dependent Record】
      - 模块与函子 *)

(** 关于典范结构的介绍，以及典范结构与类型类的对比，可参考以下文献：

       - Assia Mahboubi and Enrico Tassi. Canonical Structures for the
         working Coq user. In Sandrine Blazy, Christine Paulin, and
         David Pichardie, editors, ITP 2013, 4th Conference on
         Interactive Theorem Proving, volume 7998 of LNCS, pages
         19–34, Rennes, France, 2013. Springer.
         {https://hal.inria.fr/hal-00816703v1/document}

       - Gonthier et al., "How to make ad hoc proof automation less ad
         hoc", JFP 23 (4): 357–401, 2013.（该论文解释了类型类的一些不足，
         以及为何 [mathcomp] 库选择使用典范结构。）

    关于类型类与依值记录体的有益讨论可见：
    {https://stackoverflow.com/questions/29872260/coq-typeclasses-vs-dependent-records}
*)

(* ################################################################# *)
(** * 专家建议 *)

(** 在编写本章期间，我们在 [coq-club] 邮件列表上向社区成员请教了预防与调试
    类型类困惑的最佳技巧，以及在类型类与其他大型结构化机制（如模块和典范结构）
    之间做出选择的最佳实践。我们收到了许多慷慨的回复，日后应当加以消化并融入
    前文内容。目前先基本按原样收录于此（仅为便于阅读略作编辑）。 *)

(* ================================================================= *)
(** ** Matthieu Sozeau *)

(** 类型类解析诉诸不受限的证明搜索，这无疑是一把双刃剑。报错信息往往只告诉你
    证明搜索失败以及初始问题，而通常你需要查看解析步骤的跟踪记录，才能弄清
    缺少了什么，或者在最坏情况下是什么导致搜索发散。若你编写的是显而易见的
    递归实例、不在搜索中混入计算（例如在实例匹配所需的索引中发生展开），且不
    产生依值子目标，那么你基本就是在写 Haskell 98 风格的实例，应当能获得同样
    的「简洁性」。

    对于更复杂的用例（索引中含项、存在依赖与计算），我认为遇到意外失败时必须
    借助调试输出（[Set Typeclasses Debug]）。通过 [Check] 等命令测试该逻辑
    程序，是探索证明搜索结果的好办法。也可以切换到策略模式，观察
    [typeclasses eauto] 的行为来进行交互式调试。我们面对的是与逻辑编程相同的
    问题，据我所知并不存在调试这类程序的银弹。

    新手常见的几类问题包括：实例缺失（可通过覆盖测试来预防或发现）；搜索发散
    （通过查看跟踪记录即可理解，通常是因为传递性或对称性这类危险实例未加限制
    或移除，有时则是因为转换使某个实例总是适用）；以及歧义，即用户未得到预期
    的实例（主要由重叠引起，此时优先级能派上用场）。

    模块（相较于类型类）的一大优势在于一切都是显式的，但抽象成本稍高，因为
    通常不得不将整个模块函子化而非仅针对单个函数，且常需将签名与实现分开
    书写。一条经验法则是：若同一类型或索引可能对应同一接口的多个实例，则优先
    选用模块，不过通过添加更多索引来区分实例也是一种可行方案。 *)

(* ================================================================= *)
(** ** John Wiegley *)

(** 有一件事总让我栽跟头：在 Rocq 中很容易写出重叠实例而不会收到任何警告
    （不像 Haskell 那样保证解析总是选出唯一实例）。这迫使我经常使用：

   Typeclasses eauto := debug.

    然后切换到我的 *coq* 缓冲区，查看究竟是哪次查找没有解析到我预期的实例。
    通常可通过以下两种方式之一解决：

      - 修改重叠实例的「优先级」（这是 Haskell 中做不到的）。
      - 将 [Instance] 改为 [Definition]，这样仍可将其作为显式传递的字典使用，
        但会将其从自动解析中移除。

    另一个常坑到我的场景是：我为一个类型类定义了实例，随后打算编写一个使用该
    类型类的函数，却忘了把它列为参数。在 Haskell 中这会报错，但在 Rocq 中它
    只会直接解析为作用域内最后定义的全局实例。

    例如，假设我写了一个使用函子的函数，却忘了提及该函子：

   Definition foo (C D : Category) (x y : C) (f : x ~> y)
              : fobj x ~> fobj y :=
     fmap f.

    在 Haskell 中这会报错，提示没有可用的 Functor。但在 Rocq 中，它会选用
    作用域内优先级最高的 [C --> D] 函子实例并通过类型检查。我通常要等到尝试
    使用 [foo] 时发现该 Functor 过于具体，或者开启 [Printing All] 查看 `foo`
    的定义时，才会意识到发生了什么。然而，有时 `foo` 埋藏在表达式深处，此时
    失败原因根本无从察觉。

    另一种解决思路是手动确保不存在可能重叠的 [Instance] 定义（例如不为
    [C --> D] 提供通用 [Instance]，而只定义特定范畴到特定范畴的实例，尽管如此
    我仍可能为同一类型定义多个函子）。要是能把这种情况设为报错就好了。

    最后，还有令人头疼的【菱形问题|Diamond Problem】，它出现在将类型类作为
    记录体成员而非类型索引来引用时：

   Class Foo := {
     method : Type -> Type
   }.

   Class Bar := {
     bar_is_foo :> Foo
   }.

   Class Baz := {
     baz_is_foo :> Foo
   }.

   Class Oops := {
     oops_is_bar :> Bar
     oops_is_baz :> Baz
   }.

    [Oops] 引用了两个 [Foo]，我需要显式证据才能知道它们是同一个 [Foo]。我用
    索引来绕开这个问题：

   Class Foo := {
     method : Type -> Type
   }.

   Class Bar (F : Foo) := {
   }.

   Class Baz (F : Foo) := {
   }.

   Class Oops (F : Foo) := {
     oops_is_bar :> Bar F
     oops_is_baz :> Baz F
   }.

    只有那些可能被多重继承的类才需要像这样提升。这迫使我借助 Section 来避免
    重复，但能让 Rocq 清楚看到基类共享是显而易见的。

    对新手而言，这里最大的坑在于，遇到菱形问题时根本看不出问题所在，因为触发
    时参数是隐藏的索引，你最终会面对类似这样的目标：

   A, B : Type
   F : Foo
   O : Oops
   H : @method (@bar_is_foo (@oops_is_bar O)) A = @method F B
   --------------------
   @method F A = @method F B

    若不先在 H 中化简，此处无法使用 [apply]。然而你最初看到的却是：

   A, B : Type
   F : Foo
   O : Oops
   H : method A = method B
   --------------------
   method A = method B

    对新手来说，此时知道要开启 [Printing All] 绝非理所当然，但只要遇到「看似
    显然却行不通」的情况，这很快就会成为你的条件反射。

    除此之外，我在自己的库中大量使用类型类，也非常喜欢它们提供的便利。我有一
    个范畴论库几乎完全基于类型类构建；在学会如何「顺应 Rocq」让一切运转顺畅
    之前，上面提到的每个问题我都踩过一遍。 *)

(* ================================================================= *)
(** ** Michael Soegtrop *)

(** 起初最让我头疼的，是某些类型类带有隐式参数。当这些参数的嵌套层级较浅时，
    一切运作良好；但一旦参数嵌套变深，就会出现归一耗时过长、错误信息晦涩难懂
    的问题。此外，在后续证明中可能需要类型类不同参数之间满足特定关系，而这些
    关系在初次解析时并未显式给出，结果选中的实例与这些要求不兼容（尽管存在
    兼容的实例）。解决办法通常是显式指定部分隐式参数，尤其是它们彼此间的关系。
    把某些内容写显式的另一大好处，是更容易看清实际发生了什么。 *)

(* ================================================================= *)
(** ** Abhishek Anand *)

(** 类型类归根结底只是利用证明搜索来推导某些隐式参数。底层的模块化机制（即
    利用归纳定义「存在类型」的能力）在 Rocq 中【一直】存在；类型类只是减少
    了冗余，因为更多参数如今能够自动推导而设为隐式。依赖证明搜索往往会带来
    可预测性方面的隐忧，因此关于如何驾驭证明搜索的指导会非常有用：Chlipala
    所著《Certified Programming with Dependent Types》(CPDT) 第 13 章可作为
    使用类型类的良好背景知识。另外也要牢记：若类型类解析未能实例化某个隐式
    参数，可以手动提供部分或全部此类参数。通常只需提供一个隐式参数，就能为
    推导引擎提供足够线索来推导出其余全部参数。我认为强调「类型类参数本质上
    就是隐式参数」非常重要。

    此外，类型类与记录体的另一项设计抉择是是否进行【解包|Unbundling】。以下
    论文为解包提供了极佳的论证：
    Spitters, Bas, and Eelis Van Der Weegen.
    《Type Classes for Mathematics in Type Theory》.
    MSCS 21, no. Special Issue 04 (2011): 795–825.
    doi:10.1017/S0960129511000119.
    {https://arxiv.org/pdf/1102.1323v1.pdf}.

    我认为上述论文还遗漏了一个支持解包的理由：我见过许多库一开始就定义一个
    接口（比如 I），把它们【可能】用到的【所有】操作（及其正确性性质）全都
    打包进去，然后让库（比如 L）中的【所有】条目都按 I 参数化。这种打包做法
    的问题在于，只要缺少接口 I 中的【任何】一个操作（或操作逻辑性质的证明），
    就无法使用库中的【任何】部分，哪怕那部分根本不需要该操作：我就曾遇到过
    被迫去凑一个 90% 的库代码压根不用的操作、却根本凑不出来的情况。而采用
    解包方式时，可以借助 Rocq 的 Section 机制，确保定义和证明仅依赖于它们
    实际用到的接口条目，而非依赖一个庞大的打包体。 *)

(* ################################################################# *)
(** * 延伸阅读 *)

(** 关于 Haskell 中类型类的起源：
      - How to make ad-hoc polymorphism less ad hoc Philip Wadler and
        Stephen Blott. 16'th Symposium on Principles of Programming
        Languages, ACM Press, Austin, Texas, January 1989.
        {https://homepages.inf.ed.ac.uk/wadler/topics/type-classes.html}

    关于 Coq 中类型类的原始论文：
      - Matthieu Sozeau and Nicolas Oury. First-Class Type
        Classes. TPHOLs 2008.
        {https://link.springer.com/chapter/10.1007%%2F978-3-540-71067-7_23}

    本教程的参考来源：
     - Rocq 参考手册：
       {https://coq.inria.fr/refman/}
     - Castéran 与 Sozeau 的《Gentle Introduction》：
       {https://www.labri.fr/perso/casteran/CoqArt/TypeClassesTut/typeclassestut.pdf}
     - Sozeau 在宾夕法尼亚大学讲座的幻灯片：
       {https://www.cis.upenn.edu/~bcpierce/courses/670Fall12/slides.pdf}

    众多 Haskell 类型类教程中的若干篇：
     - {https://en.wikibooks.org/wiki/Haskell/Classes_and_types}
     - {http://learnyouahaskell.com/types-and-typeclasses} 与
       {http://learnyouahaskell.com/making-our-own-types-and-typeclasses}
*)

(* 2026-12-11 18:12 *)
