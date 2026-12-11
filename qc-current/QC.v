(** * QC: QuickChick 核心 *)

(* 抑制一些烦人的警告： *)
Set Warnings "-extraction-opaque-accessed,-extraction".
Set Warnings "-deprecated-dirpath-Coq".
Set Warnings "-notation-incompatible-prefix".

From Stdlib Require Import Arith Bool List ZArith. Import ListNotations.
From QuickChick Require Import QuickChick. Import QcNotation.

Require Export ExtLib.Structures.Monads.
Export MonadNotation. Open Scope monad_scope.

From Stdlib Require Import String. Local Open Scope string.

(* ################################################################# *)
(** * 生成器 *)

(** 【基于性质的随机测试|Property-Based Random Testing】的核心在于生成随机输入。 *)

(* ================================================================= *)
(** ** [G] 单子 *)

(** 在 QuickChick 中，用于生成某类型 [A] 元素的【生成器|Generator】属于类型 [G A]。
    直观上看，该类型描述了将【随机种子|Random Seed】映射到 [A] 中元素的函数。
    下文我们会看到，[G] 的内涵其实不止于此，但目前这一直觉已经足够。 *)

(** QuickChick 提供了若干用于构建生成器的原语。首先，[returnGen] 接受一个常量值，
    返回一个始终产生该值的生成器。 *)

Check returnGen.
(**

     ===> returnGen : ?A -> G ?A
*)

(** 我们可以用 [Sample] 命令观察其行为，该命令会向作为实参的生成器传入多个
    不同的随机种子： *)

(* Sample (returnGen 42).

     ===> [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
*)

(** 其次，给定 [A] 的随机生成器以及一个接受 [A] 并产生 [B] 的随机生成器的
    【函数|Function】 [f]，我们可以将二者串联成一个 [B] 的生成器：它在内部先随机
    生成一个 [A]，再将 [f] 应用到该值上。 *)

Check bindGen.
(**

     ===> bindGen : G ?A -> (?A -> G ?B) -> G ?B
*)

(** 自然，[bindGen] 的实现必须小心向两个子生成器传递不同的随机种子！ *)

(** 有了这两个原语，我们就可以将 [G] 定义为 [Monad] 【类型类|Typeclass】的实例。 *)

Section GMonadDef.

Instance GMonad : `{Monad G} | 3 :=
  {
    ret := @returnGen;
    bind := @bindGen
  }.

End GMonadDef.

(* ================================================================= *)
(** ** 原始生成器 *)

(** QuickChick 为「有序类型」提供了若干原始生成器，可通过 [choose]
    【组合子|Combinator】访问。 *)

Check @choose.
(**

     ===>
     @choose
     : forall G : Type -> Type,
       Producer G ->
       forall A : Type,
       ChoosableFromInterval A -> A * A -> G A
*)

(** [ChoosableFromInterval] 类型类描述了诸如自然数与整数（[Z]）这类原始类型 [A]，
    对它们而言，从给定区间中随机生成元素是有意义的。[Producer] 类型类是 QuickChick
    中的另一层抽象，它泛化了生成器，同时也涵盖【枚举器|Enumerator】，目前你可以放心
    忽略它。
*)

Print ChoosableFromInterval.
(**

     ===>
     Record ChoosableFromInterval (A : Type) : Type :=
       Build_ChoosableFromInterval
       { super : Ord A;
         randomR : A * A -> RandomSeed -> A * RandomSeed;
         ...
       }.
*)

(* Sample (choose (0,10)).

     ===> [ 1, 2, 1, 9, 8, 10, 3, 6, 0, 1, 8 ]
*)

(** **** 练习： 1 star，标准，可选 (cfi)

    打印出 [ChoosableFromInterval] 的完整定义。你能理解它的含义吗？

    [] *)

(* ================================================================= *)
(** ** 列表 *)

(** 由于列表是非常常用的复合数据类型，QuickChick 为其提供了专门的组合子：
    [listOf] 和 [vectorOf]。 *)

(** [listOf] 组合子接受一个 [A] 类型元素的生成器作为输入，返回一个 [A] 列表的
    生成器。 *)

Check listOf.
(**

     ===> listOf : G ?A -> G (list ?A)
*)

(* Sample (listOf (choose (0,4))).

     ===>
      [ [ 0, 3, 2, 0 ],
        [ 1, 3, 4, 1, 0, 3, 0, 2, 2, 3, 2, 2, 2, 0, 4, 2, 3, 0, 1 ],
        [ 3, 4, 3, 1, 2, 4, 4, 1, 0, 3, 4, 3, 2, 2, 4, 4, 1 ],
        [ 0 ],
        [ 4, 2, 3 ],
        [ 3, 3, 4, 0, 1, 4, 3, 2, 4, 1 ],
        [ 0, 4 ],
        [  ],
        [ 1, 0, 1, 3, 1 ],
        [ 0, 0 ],
        [ 1, 4 ],
        [ 4, 3, 2, 0, 2, 2, 4, 0 ],
        [ 1, 1, 0, 0, 1, 4 ],
        [ 2, 0, 2, 1, 3, 3 ],
        [ 4, 3, 3, 0, 1 ],
        [ 3, 3, 3 ],
        [ 3, 2, 4 ],
        [ 1, 2 ],
        [  ],
        [  ] ]
*)

(** 第二个组合子 [vectorOf] 额外接受一个数值实参 [n]，指定待生成列表的长度。 *)

Check vectorOf.
(**

     ===> vectorOf : nat -> G ?A -> G (list ?A)
*)

(* Sample (vectorOf 3 (choose (0,4))).

     ===>
      [ [0, 1, 4],
        [1, 1, 0],
        [3, 3, 3],
        [0, 2, 1],
        [1, 3, 2],
        [3, 3, 0],
        [3, 0, 4],
        [2, 3, 3],
        [3, 2, 4],
        [1, 2, 3],
        [2, 0, 4]  ]
*)

(** 这引出了一个问题。[vectorOf] 如何决定所生成列表的大小显而易见（因为是我们
    告诉它的！），但 [listOf] 又是如何决定的呢？答案隐藏在 [G] 内部。

    除了处理随机种子的传递之外，[G] 【单子|Monad】还维护了一个「当前最大大小」
    （如果你熟悉这个术语，它类似于【读取器单子|Reader Monad】的风格）：这是一个
    自然数，可用作所生成对象深度的上界。 *)

(** 在内部，[G A] 只是 [nat -> RandomSeed -> A] 的同义词。 *)

Module DefineG.

Inductive G (A:Type) : Type :=
| MkG : (nat -> RandomSeed -> A) -> G A.
Arguments MkG {A}.

End DefineG.

(** 在搜索【反例|Counterexample】时，QuickChick 会逐步尝试越来越大的大小上界 [n]，
    从而循序渐进地探索搜索空间的更深处。

    每个生成器都可以自由决定如何解释该大小上界，系统并不会【强制】保证生成器一定
    关注它；不过，在编写生成器时遵守这一上界是良好的实践。 *)

(* ================================================================= *)
(** ** 自定义生成器 *)

(** 自然，我们也需要为用户自定义的数据类型编写生成器。下面这个简单的类型可供
    练手： *)

Inductive color := Red | Green | Blue | Yellow.

(** 为了让 [Sample] 等命令能够显示颜色，我们应当将 [color] 声明为 [Show]
    类型类的实例： *)

#[export] Instance show_color : Show color :=
  {| show c :=
       match c with
         | Red    => "Red"
         | Green  => "Green"
         | Blue   => "Blue"
         | Yellow => "Yellow"
       end
  |}.

(** 要生成随机颜色，我们只需从构造子 [Red]、[Green]、[Blue] 或 [Yellow] 中
    挑选一个。这可以用 [elems_] 实现。 *)

Check elems_.
(**

     ===> elems_ : ?A -> list ?A -> G ?A
*)

Definition genColor' : G color :=
  elems_ Red [ Red ; Green ; Blue ; Yellow ].

(* Sample genColor'.

     ===>
   [Red, Green, Blue, Blue, Red, Yellow, Blue, Red, Blue, Blue, Red]
*)

(** [elems_] 的第一个实参用作默认结果。若其列表实参非空，则 [elems_] 返回的
    生成器始终从该列表中挑选元素；否则该生成器始终返回默认对象。这满足了 Rocq 的
    全函数检查器的要求，却使 [elems_] 用起来略显繁琐，因为它的第二个实参通常是
    非空常量列表。 *)

(** 为了让常见情形更顺手，QuickChick 提供了便捷的【记法|Notation】，能够自动提取
    默认元素。 *)

(**

     " 'elems' [ x ] "
         := elems_ x (cons x nil)
     " 'elems' [ x ; y ] "
         := elems_ x (cons x (cons y nil))
     " 'elems' [ x ; y ; .. ; z ] "
         := elems_ x (cons x (cons y (.. (cons z nil))))
*)

(** 有了 [elems]，我们就能按理想的方式编写 [color] 生成器。 *)

Definition genColor : G color :=
  elems [ Red ; Green ; Blue ; Yellow ].

(* Sample genColor.

     ===> [Red, Green, Blue, Blue, Red, Yellow, Blue, Red, Blue, Blue, Red]
*)

(** 对于更复杂的代数数据类型（ADT），QuickChick 提供了更多组合子。

    我们用大家最喜爱的数据类型（树）来展示它们！ *)

(** 我们的树是标准的多态二叉树，要么是叶节点 [Leaf]，要么是包含 [A] 类型载荷与
    两棵子树的节点 [Node]。 *)

Inductive Tree A :=
| Leaf : Tree A
| Node : A -> Tree A -> Tree A -> Tree A.

Arguments Leaf {A}.
Arguments Node {A} _ _ _.

(** 在编写树的生成器之前，我们同样先给出一个直接的 [Show] 实例。（之所以需要
    局部的 [let fix] 声明，是因为 Rocq 的类型类与 Haskell 不同，不会自动递归。
    我们也可以选择用单独的顶层 [Fixpoint] 来定义 [aux]。） *)

#[export] Instance showTree {A} `{_ : Show A} : Show (Tree A) :=
  {| show := let fix aux t :=
       match t with
         | Leaf => "Leaf"
         | Node x l r =>
             "Node (" ++ show x ++ ") ("
                      ++ aux l ++ ") ("
                      ++ aux r ++ ")"
       end
     in aux
  |}.

(** 这就引出了我们的第一个生成器【组合子|Combinator】，名为 [oneOf_]。 *)

Check oneOf_.
(**

     ===> oneOf_ : G ?A -> list (G ?A) -> G ?A
*)

(** 该组合子接受一个默认生成器与一个生成器列表，以均匀随机的方式从列表中挑选
    一个生成器（若列表为空，则选用默认生成器）。与 [elems_] 类似，QuickChick
    引入了更便捷的记法 [oneOf] 来隐藏这个默认元素。 *)

(** 接下来，Rocq 的【终止检查器|Termination Checker】会阻止我们搬起石头砸自己的脚！

    最「显而易见」的初次尝试是下面这个函数 [genTree]：它要么生成一个 [Leaf]，
    要么生成一个 [Node]，后者的两棵子树递归生成，其载荷由 [A] 类型元素的生成器
    [g] 产生。 *)

(**

     Fixpoint genTree {A} (g : G A) : G (Tree A) :=
        oneOf [ ret Leaf ;;
                liftM3 Node g (genTree g) (genTree g) ].
*)

(** 当然，这个不动点无法通过 Rocq 的终止检查器。若试着非形式化地为它辩护，
    人们起初可能会说，随机生成总会在某个时刻选到 [Leaf]，因此最终会终止。但终止
    检查器无法理解此类概率推理。此外，即便在非形式化层面上，这种推理也是错误的：
    每次我们选择生成一个 [Node]，都会分出两条独立的分支，且两条分支都必须以叶节点
    结束。不难证明，所生成树的【期望|Expected】大小实际上是无穷大！ *)

(** 解决办法是采用 Rocq 用户熟悉的标准「燃料」习语：添加自然数形参 [sz]，在每次
    递归调用时递减该大小；当它降为 [O] 时，始终生成 [Leaf]。如此一来，初始形参
    [sz] 便充当了树深度的上界。 *)

Fixpoint genTreeSized {A} (sz : nat) (g : G A) : G (Tree A) :=
  match sz with
    | O => ret Leaf
    | S sz' =>
        oneOf [
          ret Leaf ;
          liftM3 Node g (genTreeSized sz' g) (genTreeSized sz' g)
        ]
  end.

(* Sample (genTreeSized 3 (choose(0,3))).

     ===>
       [ Leaf,
         Leaf,
         Node (3) (Node (0) (Leaf) (Leaf))
                  (Node (2) (Leaf) (Node (3) (Leaf) (Leaf))),
         Leaf,
         Leaf,
         Leaf,
         Node (1) (Leaf) (Node (1) (Leaf) (Node (0) (Leaf) (Leaf))),
         Leaf,
         Node (3) (Leaf) (Leaf),
         Node (1) (Leaf) (Leaf),
         Leaf,
         Leaf,
         Node (0) (Leaf) (Node (0) (Leaf) (Node (2) (Leaf) (Leaf))),
         Node (0) (Node (2) (Node (3) (Leaf) (Leaf)) (Leaf)) (Leaf),
         Node (0) (Leaf) (Leaf),
         Leaf,
         Leaf,
         Leaf,
         Leaf,
         Leaf ]
*)

(** 虽然这个生成器成功避免了非终止，但仅凭观察 [Sample] 的结果就能发现一个问题：
    它产生的 [Leaf] 实在太多了！其实这并不意外，因为有一半的概率我们在一开始就
    直接生成了 [Leaf]。 *)

(** 若使用表达力更强的 QuickChick 组合子 [freq_]，将分布偏向 [Node]，我们就能更
    频繁地得到更大的树。 *)

Check freq_.
(**

     ===> freq_ : G ?A -> list (nat * G ?A) -> G ?A
*)

(** 与 [oneOf] 类似，我们通常使用一个便捷的派生记法 [freq]，它接受一个生成器列表，
    每个生成器都附带一个自然数作为权重。例如，在下面的生成器中，生成 [Leaf] 的
    概率为 1 / (sz + 1)，其余 sz / (sz + 1) 的概率则生成 [Node]。 *)

Fixpoint genTreeSized' {A} (sz : nat) (g : G A) : G (Tree A) :=
  match sz with
    | O => ret Leaf
    | S sz' =>
        freq [ (1,  ret Leaf) ;
               (sz, liftM3 Node g (genTreeSized' sz' g)
                                  (genTreeSized' sz' g))
             ]
  end.

(* Sample (genTreeSized' 3 (choose(0,3))).

     ===>
         [ Node (3) (Node (1) (Node (3) (Leaf) (Leaf)) (Leaf))
                    (Node (0) (Leaf) (Node (3) (Leaf) (Leaf))),
           Leaf,
           Node (2) (Node (1) (Leaf) (Leaf)) (Leaf),
           Node (0) (Leaf) (Node (0) (Node (2) (Leaf) (Leaf))
                                     (Node (0) (Leaf) (Leaf))),
           Node (1) (Node (2) (Leaf) (Node (0) (Leaf) (Leaf))) (Leaf),
           Node (0) (Node (0) (Leaf) (Node (3) (Leaf) (Leaf)))
                    (Node (2) (Leaf) (Leaf)),
           Node (1) (Node (3) (Node (2) (Leaf) (Leaf)) (Node (3) (Leaf) (Leaf)))
                    (Node (1) (Leaf) (Node (2) (Leaf) (Leaf))),
           Node (0) (Node (0) (Node (0) (Leaf) (Leaf)) (Node (1) (Leaf) (Leaf)))
                    (Node (2) (Node (3) (Leaf) (Leaf)) (Node (0) (Leaf) (Leaf))),
           Node (2) (Node (2) (Leaf) (Leaf)) (Node (1) (Node (2) (Leaf) (Leaf))
                                                       (Node (2) (Leaf) (Leaf))),
           Node (2) (Node (3) (Node (2) (Leaf) (Leaf)) (Leaf))
                    (Node (0) (Node (2) (Leaf) (Leaf)) (Leaf)),
           Leaf,
           Node (2) (Node (3) (Node (3) (Leaf) (Leaf)) (Leaf)) (Leaf),
           Leaf,
           Node (1) (Leaf) (Leaf),
           Leaf,
           Node (1) (Node (2) (Leaf) (Node (3) (Leaf) (Leaf)))
                    (Node (0) (Leaf) (Node (1) (Leaf) (Leaf))),
           Leaf,
           Node (3) (Node (0) (Node (0) (Leaf) (Leaf)) (Leaf))
                    (Node (0) (Leaf) (Node (2) (Leaf) (Leaf))),
           Node (2) (Node (2) (Node (0) (Leaf) (Leaf)) (Leaf))
                    (Node (1) (Leaf) (Node (2) (Leaf) (Leaf))),
           Leaf ]
*)

(** 这样看起来好多了。 *)

(** **** 练习： 2 stars，标准 (genListSized)

    仿照 [genTreeSized']，为列表编写一个【带大小生成器|Sized Generator】。 *)

(* 在这里填写

    [] *)

(** **** 练习： 3 stars，标准 (genColorOption)

    为 [option color] 类型的值编写一个自定义生成器，使其大约有 1/10 的概率生成
    [None]，且生成 [Some Red] 的频率是其他颜色的三倍。 *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 检查器 *)

(** 为了展示如何利用这类生成器寻找反例，假设我们定义一个对树求「镜像」的函数，
    即递归交换树的左右子树。 *)

Fixpoint mirror {A : Type} (t : Tree A) : Tree A :=
  match t with
    | Leaf => Leaf
    | Node x l r => Node x (mirror r) (mirror l)
  end.

(** 要表述关于 [mirror] 的性质，我们需要树上的结构相等测试。借助 [Dec] 类型类
    与 [dec_eq] 【策略|Tactic】，只需极少的工作就能得到它。 *)

#[export] Instance eq_dec_tree (t1 t2 : Tree nat) : Dec (t1 = t2).
Proof. constructor; dec_eq. Defined.

(** 我们预期对一棵树求两次镜像应当得到原来的树。 *)

Definition mirrorP (t : Tree nat) := (mirror (mirror t)) = t?.

(** 现在我们希望用生成器创建大量随机树，并对每一棵树检查 [mirrorP] 返回 [true]
    还是 [false]。

    换句话说，我们希望用 [mirrorP] 构建一个【测试结果的生成器】。

    让我们看看这是如何实现的。 *)

(** （我们先打开一个演练模块，以便展示 QuickChick 实际定义的简化版本。） *)

Module CheckerPlayground1.

(** 首先，我们需要一个表示测试结果的类型，姑且称之为 [Result]。目前，可将
    [Result] 视为仅包含构造子 [Success] 和 [Failure] 的枚举类型。 *)

Inductive Result := Success | Failure.

#[export] Instance showResult : Show Result :=
  {
    show r := match r with Success => "Success" | Failure => "Failure" end
  }.

(** 然后就可以将【检查器|Checker】类型 [Checker] 定义为 [G Result]。 *)

Definition Checker := G Result.

(** 也就是说，一个 [Checker] 体现了以某种随机方式测试某个命题真假的方法：当应用
    于一个随机种子时，它会返回 [Success]（表示该命题通过了此次测试）或 [Failure]
    （表示此次测试证明该命题为假）。

    用不同种子对一个 [Checker] 多次采样，就会执行许多不同的测试。 *)

(** 要检查 [mirrorP]，我们需要一种从「树到布尔值的函数」构建 [Checker] 的方法。

    实际上，我们会希望基于许多不同类型构建 [Checker]。因此，让我们先定义一个
    类型类 [Checkable]，其中 [Checkable A] 的实例提供将 [A] 转换为 [Checker] 的
    方法。 *)

Class Checkable A :=
  {
    checker : A -> Checker
  }.

(** 为 [bool] 提供 [Checkable] 实例非常容易。 *)

#[export] Instance checkableBool : Checkable bool :=
  {
    checker b := if b then ret Success else ret Failure
  }.

(** 也就是说，布尔值 [true] 能通过我们对它施加的所有测试（即 [checker] 的结果是
    一个对任意种子都返回 [true] 的 [G]），而 [false] 在所有测试中都会失败。 *)

(** 让我们看看对我们最喜欢的布尔值 [true] 和 [false] 的检查器进行采样会发生什么。 *)

(** （我们需要退出演练模块才能执行 [Sample]，因为 [Sample] 内部是通过提取到 OCaml
    实现的，而在 [Module] 内部提取通常无法工作。） *)

End CheckerPlayground1.

(* Sample (CheckerPlayground1.checker true).

     ===>
      [Success, Success, Success, Success, Success, Success, Success,
       Success, Success, Success, Success]
*)

(* Sample (CheckerPlayground1.checker false).

     ===>
      [Failure, Failure, Failure, Failure, Failure, Failure, Failure,
       Failure, Failure, Failure, Failure]
*)

(** 到目前为止我们所做的看起来可能有些奇怪，因为这些检查器总是生成相同的
    结果。稍后我们会让事情变得更有趣，不过先暂停一下，再定义一个 [Checkable] 的
    基本实例。 *)

(** 【可判定|Decidable】的 [Prop] 与布尔值相差无几，因此我们也应当能从中构建
    检查器。 *)

Module CheckerPlayground2.
Export CheckerPlayground1.

#[export] Instance checkableDec `{P : Prop} `{Dec P} : Checkable P :=
  {
    checker p := if P? then ret Success else ret Failure
  }.

(** （这个定义看起来有点奇怪，因为它没有使用实参 [p]。直观上看，[p] 中的全部信息
    早已编码在 [P] 中了！） *)

(** 现在假设我们提出一对（可判定的）猜想： *)

Conjecture c1 : 0 = 42.
Conjecture c2 : 41 + 1 = 42.

End CheckerPlayground2.

(** 可判定 [Prop] 的 [Checkable] 实例令人颇感惊奇之处在于：尽管这些只是
    【猜想|Conjecture】（我们尚未证明它们，因此 Rocq 内部为其保留的「证据」只是
    未实例化的「evar」），我们仍然可以从中构建检查器并进行采样！（为什么？从技术
    上讲，这是因为可判定性质的 [Checkable] 实例根本不会查看它的实参。） *)

(*  Sample (CheckerPlayground1.checker CheckerPlayground2.c1).

     ===>
      [Failure, Failure, Failure, Failure, Failure, Failure, Failure,
       Failure, Failure, Failure, Failure]
*)

(* Sample (CheckerPlayground1.checker CheckerPlayground2.c2).

     ===>
      [Success, Success, Success, Success, Success, Success, Success,
       Success, Success, Success, Success]
*)

(** 再次说明，直觉在于：尽管我们没有给出证明（而且在第一种情况下根本不可能给出！），
    但由于这些猜想是可判定的，Rocq 已经「知道」每个猜想的证明或反证。 *)

Module CheckerPlayground3.
Import CheckerPlayground2.

(** 现在回到 [mirrorP]。

    我们已经看到 [mirrorP] 的结果是 [Checkable] 的。我们需要的是一种方法，能够接受
    返回可检查对象的函数，并使该函数本身也成为可检查的。

    只要该函数的实参类型是我们知道如何生成的，就能轻松做到这一点！ *)

Definition forAll {A B : Type} `{Checkable B}
             (g : G A) (f : A -> B)
           : Checker :=
  a <- g ;;
  checker (f a).

End CheckerPlayground3.

(** 让我们试一试！

    首先回到颜色的例子，执行一次简单的检查。我们可以定义一个布尔测试，对 [Red]
    返回 [true]，对其他颜色返回 [false]。 *)

Definition isRed c :=
  match c with
    Red => true
  | _ => false
  end.

(** 由于我们能够生成 [color] 的元素，并且拥有 [bool] 的 [Checkable] 实例，我们
    可以将 [forAll] 应用到 [isRed] 上，并对所得的 [Checker] 采样以运行若干测试。 *)

(* Sample (CheckerPlayground3.forAll genColor isRed).

     ===>
      [Success, Failure, Failure, Failure, Success, Failure,
       Failure, Success, Failure, Failure, Success]
*)

(** 看来并非所有颜色都是 [Red]。

    了解这一点挺不错。 *)

(** 现在回到一个更贴近实际的例子。[mirrorP] 表现如何？ *)

(*
Sample (CheckerPlayground3.forAll
          (genTreeSized' 3 (choose(0,3)))
          mirrorP).
*)
(**

     ===>
      [Success, Success, Success, Success, Success, Success, Success,
       Success, Success, Success, Success]
*)

(** 太棒了：看来许多测试都成功了，这个性质也许是真的。 *)

(** 相反，让我们试着定义一个错误的性质，看看能否检测出它的错误…… *)

Definition faultyMirrorP (t : Tree nat) := (mirror t) = t ?.

(*
Sample (CheckerPlayground3.forAll
          (genTreeSized' 3 (choose(0,3)))
          faultyMirrorP).
*)
(**

     ===>
      [Failure, Success, Failure, Success, Success, Success, Failure,
       Success, Failure, Failure, Success]
*)

(** 很好，如预期一样，现在有相当数量的测试失败了。 *)

(** 只有一个小问题：失败的测试究竟【是】哪些？通过观察采样结果，我们能看出性质是
    错误的，却看不到反例！

    为了解决这个问题，我们可以回到起点，扩充 [Result] 类型以记录导致失败的反例。 *)

Module CheckerPlayground4.

Inductive Result :=
  | Success : Result
  | Failure : forall {A} `{Show A}, A -> Result.

#[export] Instance showResult : Show Result :=
  {
    show r := match r with
                Success => "Success"
              | Failure a => "Failure: " ++ show a
              end
  }.

Definition Checker := G Result.

Class Checkable A :=
  {
    checker : A -> Checker
  }.

#[export] Instance showUnit : Show unit :=
  {
    show u := "tt"
  }.

(** [bool] 和 [Dec] 检查器的失败分支除了 [Failure] 之外不需要记录任何内容，因此
    我们放入 [tt]（[unit] 类型的唯一值）作为「失败原因」。 *)

#[export] Instance checkableBool : Checkable bool :=
  {
    checker b := if b then ret Success else ret (Failure tt)
  }.

#[export] Instance checkableDec `{P : Prop} `{Dec P} : Checkable P :=
  {
    checker p := if P? then ret Success else ret (Failure tt)
  }.

(** 有趣的情形在于 [forAll] 组合子。在这里，我们在失败分支中【确实】有有用的信息
    需要记录，即导致失败的实参。 *)

Definition forAll {A B : Type} `{Show A} `{Checkable B}
                  (g : G A) (f : A -> B)
                : Checker :=
  a <- g ;;
  r <- checker (f a) ;;
  match r with
    Success => ret Success
  | Failure b => ret (Failure (a,b))
  end.

(** 注意，我们没有直接返回 [Failure a]，而是将 [a] 与解释 [f a] 失败原因的 [b]
    打包在一起。这使我们能够连续串联多个 [forAll]，并将它们的全部结果捕获在一个
    嵌套元组中。 *)

End CheckerPlayground4.

(*
Sample (CheckerPlayground4.forAll
          (genTreeSized' 3 (choose(0,3)))
          faultyMirrorP).
*)
(**

     ===>
      [Failure: (Node (2) (Node (3) (Node (2) (Leaf) (Leaf)) (Leaf))
                          (Node (0) (Node (2) (Leaf) (Leaf)) (Leaf)), tt),
      Success,
      Failure: (Node (2) (Node (3) (Node (3) (Leaf) (Leaf)) (Leaf)) (Leaf), tt),
      Success, Success, Success,
      Failure: (Node (1) (Node (2) (Leaf) (Node (3) (Leaf) (Leaf)))
                         (Node (0) (Leaf) (Node (1) (Leaf) (Leaf))), tt),
      Success,
      Failure: (Node (3) (Node (0) (Node (0) (Leaf) (Leaf)) (Leaf))
                         (Node (0) (Leaf) (Node (2) (Leaf) (Leaf))), tt),
      Failure: (Node (2) (Node (2) (Node (0) (Leaf) (Leaf)) (Leaf))
                         (Node (1) (Leaf) (Node (2) (Leaf) (Leaf))), tt),
      Success]
*)

(** 错误被多次发现，而且报告了具体的反例：真不错！ *)

(** [QuickChick] 命令所做的正是反复从生成器中采样，区别仅在于它不会运行固定次数的
    测试并以列表返回结果，而是只运行到找到第一个反例为止。 *)

(*
QuickChick
  (forAll
     (genTreeSized' 3 (choose(0,3)))
     faultyMirrorP).
*)
(**

     ===>
     QuickChecking (forAll (genTreeSized' 3 (choose (0, 3))) faultyMirrorP)

     Node (0) (Node (0) (Node (2) (Leaf) (Leaf))
                        (Node (1) (Leaf) (Leaf)))
              (Node (1) (Node (0) (Leaf) (Leaf)) (Leaf))

     *** Failed after 1 tests and 0 shrinks. (0 discards)
*)

(** 然而，这些反例本身仍有不足之处：它们都比真正展示 [faultyMirrorP] 错误行为
    所需的大小要大得【多】。

    这正是【缩减|Shrinking】大显身手的地方。 *)

(* ################################################################# *)
(** * 缩减 *)

(** 缩减（有时也称为【差分调试|Delta Debugging】）是指在给定某性质的一个反例后，
    （贪心地）搜索更小反例的过程。

    给定类型为 [A -> list A] 的缩减函数 [s] 以及已知能证伪性质 [P] 的 [A] 类型值
    [x]，QuickChick 会依次对 [s x] 中的每个元素尝试 [P]，直到找到另一个反例。
    接着，它从这个新反例出发重复该过程，直至到达这样一点：[x] 使性质 [P] 失败，
    但 [s x] 中的每个元素都通过测试。此时的 [x] 便是一个「【局部极小|Locally Minimal】」
    反例。 *)

(** 显然，这一贪心算法只有在对所有 [x]，[s x] 中的每个元素都严格「小于」
    [x] 时才能正常工作，也就是说，在 [x] 的类型上应当存在某个全序，使得 [s] 在该
    序下严格递减。这是【缩减器|Shrinker】的基本正确性要求。QuickChick 自动派生的
    所有缩减器都保证满足这一要求，但若你自行编写缩减器，则需要小心维护它。 *)

(** 下面是 [color] 的缩减器。 *)

#[export] Instance shrinkColor : Shrink color :=
  {
    shrink c :=
      match c with
      | Red => [ ]
      | Green => [ Red ]
      | Blue => [ Red; Green ]
      | Yellow => [ Red; Green; Blue ]
      end
  }.

(** 大多数时候，缩减函数应尽量返回比输入「仅小一步」的元素。例如，考虑 QuickChick
    为列表提供的默认缩减函数。 *)

Print shrinkList.
(**

     ===>
       shrinkList =
         fun (A : Type) (H : Shrink A) =>
            {| shrink := shrinkListAux shrink |}
       : forall A : Type, Shrink A -> Shrink (list A)

*)

Print shrinkListAux.
(**

     ===>
       shrinkListAux =
         fix shrinkListAux (A : Type) (shr : A -> list A) (l : list A) :
           list (list A) :=
           match l with
           | [] => []
           | x :: xs =>
               ((xs :: map (fun xs' : list A => x :: xs')
                           (shrinkListAux A shr xs)) ++
                map (fun x' : A => x' :: xs) (shr x))
           end
       : forall A : Type, (A -> list A) -> list A -> list (list A)
*)

(** 空列表无法缩减，因为不存在更小的列表。一个 cons 单元可以通过三种方式缩减：
    返回列表的尾部、保持头部不变而缩减尾部，或保持尾部不变而缩减头部。由归纳法
    可知，该过程能够生成所有更小的列表。

    （进阶技巧：对于「缩减器应返回小一步的值」这条建议，有一项改进：面对可能
    很大的数据结构时，若缩减器除了返回所有「略小」的结构外，还额外返回一两个
    「小得多」的结构，有时能大幅提升性能。例如，对于大于 [2] 的数 [x]，我们
    可以将其缩减为 [0; x div 2; pred x]。） *)

(** 为树编写缩减实例同样直截了当：我们不缩减 [Leaf]，而对于 [Node]，要么返回
    左子树或右子树，要么缩减其载荷，要么缩减其中一棵子树。 *)

Open Scope list.
Fixpoint shrinkTreeAux {A}
              (s : A -> list A) (t : Tree A)
            : list (Tree A) :=
  match t with
    | Leaf => []
    | Node x l r => [l] ++ [r] ++
                    map (fun x' => Node x' l r) (s x) ++
                    map (fun l' => Node x l' r) (shrinkTreeAux s l) ++
                    map (fun r' => Node x l r') (shrinkTreeAux s r)
  end.

#[export] Instance shrinkTree {A} `{Shrink A} : Shrink (Tree A) :=
  {| shrink x := shrinkTreeAux shrink x |}.

(** 有了 [shrinkTree]，我们就可以使用性质组合子 [forAllShrink]（它是 [forAll] 的
    变体，额外接受一个缩减器作为实参）来测试诸如 [faultyMirrorP] 之类的性质。 *)

(*
  QuickChick
       (forAllShrink
          (genTreeSized' 5 (choose (0,5)))
          shrink
          faultyMirrorP).
*)
(**

     ===>
       Node (0) (Leaf) (Node (0) (Leaf) (Leaf))

       *** Failed! After 1 tests and 8 shrinks
*)

(** 现在我们得到了一个相当简洁的反例（实际上是两个真正极小的反例之一），从中
    可以轻松看出，错误行为发生在 [Node] 的两棵子树不相同时。 *)

(* ================================================================= *)
(** ** 练习：三叉树 *)

(** 为了综合练习我们目前所学的大部分内容，下面考虑一个全面但仍较简单的习题：
    【三叉树|Ternary Tree】，其节点拥有三个子节点而非两个。 *)

Inductive TernaryTree A :=
| TLeaf : TernaryTree A
| TNode :
    A -> TernaryTree A -> TernaryTree A -> TernaryTree A -> TernaryTree A.

Arguments TLeaf {A}.
Arguments TNode {A} _ _ _ _.

(** 同时考虑下面这个（可能有缺陷的？）镜像函数。我们将做一些测试，看看能发现
    它的什么问题。 *)

Fixpoint tern_mirror {A : Type} (t : TernaryTree A) : TernaryTree A :=
  match t with
    | TLeaf => TLeaf
    | TNode x l m r => TNode x (tern_mirror r) m (tern_mirror l)
  end.

(** **** 练习： 1 star，标准 (show_tern_tree)

    为三叉树编写一个 [Show] 实例。 *)

(* 在这里填写

    [] *)

(** **** 练习： 2 stars，标准 (gen_tern_tree)

    为三叉树编写一个生成器。 *)

(* 在这里填写 *)

(** 下面这行代码应当生成一批自然数三叉树。 *)
(* Sample (@genTernTreeSized nat 3 (choose (0,10))).

    [] *)

(** **** 练习： 2 stars，标准 (shrink_tern_tree)

    为三叉树编写一个缩减器。 *)

(* 在这里填写

    [] *)

(** 从根节点出发，我们可以先定义一个表示子树选择的方向，由此定义三叉树中的
    路径…… *)

Inductive direction := Left | Middle | Right.

(** 方向告诉我们要访问哪个子节点。[traverse_node] 函数根据给定的 [direction]
    访问对应的子节点。 *)

Definition traverse_node {A} (t:direction) (l m r: TernaryTree A) :=
  match t with
  | Left => l
  | Middle => m
  | Right => r
  end.

(** 三叉树中的一条路径 [path] 即为 [direction] 的列表。 *)
Definition path := list direction.

(** 我们可以按路径中的 [direction] 依次前进，遍历对应的节点。 *)

Fixpoint traverse_path {A} (p:path) (t: TernaryTree A) :=
  match t with
  | TLeaf =>
    TLeaf
  | TNode x l m r =>
    match p with
    | h :: tl => traverse_path tl (traverse_node h l m r)
    | [] => t
    end
  end.

(** 而对路径求镜像只需将整条路径中的左与右互换。 *)

Definition path_mirror := map (fun t => match t with
                                     | Left => Right
                                     | Right => Left
                                     | _ => t
                                     end).

(** 在陈述关于三叉树路径的性质之前，先为自然数三叉树定义可判定相等会很有用。 *)

#[export] Instance eq_dec_tern_tree (t1 t2 : TernaryTree nat) : Dec (t1 = t2).
Proof. constructor; dec_eq. Defined.

(** 在一棵树中按某路径遍历的结果，应当与在镜像树中按镜像路径遍历后再对结果树求
    镜像所得一致。 *)

Definition tern_mirror_path_flip (t:TernaryTree nat) (p:path) :=
  (  traverse_path p t
   = tern_mirror (traverse_path (path_mirror p) (tern_mirror t))) ?.

(** 在使用该性质测试 [tern_mirror] 之前，我们需要能够生成、显示并缩减路径。
    首先为 [direction] 定义这些操作。[direction] 的 [Show] 与 [G] 定义都很简单；
    [shrink] 则默认向左缩减。 *)

#[export] Instance showDirection : Show direction :=
  {| show x :=
       match x with
       | Left => "Left"
       | Middle => "Middle"
       | Right => "Right"
       end |}.

Definition genDirection : G direction :=
  elems [Left; Middle; Right].

#[export] Instance shrinkDirection : Shrink direction :=
  {| shrink d :=
       match d with
       | Left => []
       | Right | Middle => [Left]
       end |}.

(** 要生成路径列表，可以使用内置函数 [listOf]，它接受某类型的生成器并生成该类型
    元素的列表。对 [show] 和 [shrink]，我们同样分别使用 [showList] 和
    [shrinkList]。 *)

#[export] Instance showPath : Show path := showList.

#[export] Instance genPath : Gen path :=
  {arbitrary := listOf genDirection }.

#[export] Instance shrinkPath : Shrink path := shrinkList.

(** **** 练习： 4 stars，标准 (bug_finding_tern_tree)

    使用 [genTernTreeSized] 和 [shrinkTernTree] 找出（并修复！）[tern_mirror]
    中的所有错误。 *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 融会贯通 *)

(** 至此我们已经具备了几乎所有基本机制，但目前编写性质的方式（使用 [forAllShrink]
    并显式提供生成器与缩减器）仍然显得过于繁重。我们可以再借助一点类型类魔法来
    进一步简化它。

    首先，我们引入类型类 [Gen A]，它包含单一操作 [arbitrary]，其类型为 [G A]。 *)

Module DefineGen.

Class Gen (A : Type) :=
  {
    arbitrary : G A
  }.

End DefineGen.

(** 直观上，[Gen] 是一种将各种类型的生成器统一打包的方式，使我们不必记住它们
    各自的名称，只需统一调用 [arbitrary] 即可。 *)

#[export] Instance gen_color : Gen color :=
  {
    arbitrary := genColor
  }.

(** 接着，为了方便，我们将 [Gen] 和 [Shrink] 打包进一个 [Arbitrary] 类型类中，
    使其成为两者的子类。 *)

Module DefineArbitrary.
Import DefineGen.

Class Arbitrary (A : Type) `{Gen A} `{Shrink A}.

(** （[Arbitrary] 的空「类体」已省略。） *)

End DefineArbitrary.

(** 我们可以直接对带有可生成参数和可判定结论的量化命题调用顶层命令 [QuickChick]，
    只需陈述性质本身，其余工作交给类型类机制自动推导。

    例如，假设我们想测试下面这个猜想： *)

Conjecture every_color_is_red : forall c, c = Red.

(** 由于我们已经为 [color] 定义了 [Gen] 和 [Shrink] 实例，我们便自动获得了
    [Arbitrary] 实例。针对「forall」命题的检查器实例会使用其中的 [Gen] 部分来
    生成随机的 [color] 实参。

    为了表明结论是可判定的，我们还需要为颜色上的相等关系定义 [Dec] 实例。 *)

#[export] Instance eq_dec_color (x y : color) : Dec (x = y).
Proof. dec_eq. Defined.

(** 综合运用以上所有内容： *)

(* QuickChick every_color_is_red.

     ===>
       QuickChecking every_color_is_red
       Green
       *** Failed after 1 tests and 1 shrinks. (0 discards)
*)

(* ################################################################# *)
(** * 带大小生成器 *)

(** 假设我们想为树构建一个 [Arbitrary] 实例。

    我们希望使用 [genTreeSized']，然而该生成器需要一个额外的 [size] 实参。

    幸运的是，由于 [G] 单子本身就包含一个大小实参，我们可以将这个实参「接入」到
    [genTreeSized'] 这类生成器中。

    换句话说，我们可以定义一个算子 [sized]，它接受一个带大小生成器并生成一个
    无大小生成器。 *)

Module DefineSized.
Import DefineG.

Definition sized {A : Type} (f : nat -> G A) : G A :=
  MkG
      (fun n r =>
         match f n with
           MkG g => g n r
         end).

End DefineSized.

(** 为了简化生成器的组装，引入另一个类型类 [GenSized] 会很方便，它的实例即为
    带大小生成器。 *)

Module DefineGenSized.

Class GenSized (A : Type) :=
  {
    arbitrarySized : nat -> G A
  }.

(** 随后我们可以利用 [sized]，为所有拥有 [GenSized] 实例的类型定义一个通用的
    [Gen] 实例： *)

#[export] Instance GenOfGenSized {A} `{GenSized A} : Gen A :=
  {
    arbitrary := sized arbitrarySized
  }.

End DefineGenSized.

(** 现在，只需提供 [arbitrarySized] 的实现，就能为树定义一个 [Gen] 实例。 *)

#[export] Instance genTree {A} `{Gen A} : GenSized (Tree A) :=
  {| arbitrarySized n := genTreeSized' n arbitrary |}.

(** 最后，有了树的 [Arbitrary] 实例，我们只需将 [faultyMirrorP] 直接传给
    [QuickChick] 命令即可。 *)

(* QuickChick faultyMirrorP. *)

(** **** 练习： 2 stars，标准 (tern_tree_typeclasses)

    为 [GenSized] 和 [Shrink] 添加【类型类实例|Typeclass Instance】，使你可以直接
    执行 [QuickChick tern_mirror_path_flip]。 *)

(* 在这里填写 *)

(*QuickChick tern_mirror_path_flip.

    [] *)

(* ################################################################# *)
(** * 自动化 *)

(** 编写 [Show] 和 [Arbitrary] 实例通常并不困难，但当被测代码涉及大量新的
    [Inductive] 类型声明时，这项工作会变得枯燥乏味。为了简化该过程，[QuickChick]
    提供了一些自动化功能，可为简单数据类型自动派生此类实例！ *)

QCDerive Arbitrary for Tree.
(**

     ===> GenSizedree is defined
     ===> ShrinkTree is defined
*)
Print GenSizedTree.
Print ShrinkTree.

QCDerive Show for Tree.
(**
     ===> ShowTree is defined
*)
Print ShowTree.

(* ################################################################# *)
(** * 收集统计信息 *)

(** 在本教程前面，我们注意到 [genTreeSized] 的第一个定义似乎生成了过多的 [Leaf]
    构造子。

    在那个例子中，单凭肉眼观察 [Sample] 的几个结果，我们就察觉到测试用例的分布
    有些问题；但通常从更大规模的样本集中收集更详尽的统计信息会更有帮助。

    这正是另一个性质组合子 [collect] 的用武之地。 *)

Check @collect.
(**

     ===>
     @collect
       : forall A prop : Type, Show A -> Checkable prop ->
           A -> prop -> Checker
*)

(** 也就是说，[collect] 接受一个可检查命题并返回一个新的 [Checker]（针对同一命题）。

    与此同时，它还接受一个属于某个可 [Show] 类型 [A] 的值，并在内部记住它（存放于
    我们前文所见 [Result] 结构的扩充变体中），以便在测试结束时汇总并显示。 *)

(** 例如，假设我们这样度量 [Tree] 的大小 [size]： *)

Fixpoint size {A} (t : Tree A) : nat :=
  match t with
    | Leaf => O
    | Node _ l r => 1 + size l + size r
  end.

(** 我们可以编写一个哑性质 [treeProp] 来收集所生成树的大小。 *)

Definition treeProp (g : nat -> G nat -> G (Tree nat)) n :=
  forAll (g n (choose (0,n))) (fun t => collect (size t) true).

(* QuickChick (treeProp genTreeSized 5).

     ===>
       4947 : 0
       1258 : 1
       673 : 2
       464 : 6
       427 : 5
       393 : 3
       361 : 7
       302 : 4
       296 : 8
       220 : 9
       181 : 10
       127 : 11
       104 : 12
       83 : 13
       64 : 14
       32 : 15
       25 : 16
       16 : 17
       13 : 18
       6 : 19
       5 : 20
       2 : 21
       1 : 23

       +++ OK, passed 10000 tests
*)

(** 可以看到，有 62.5%% 的测试（(4947 + 1258) / 10000）要么是 [Leaf]，要么是
    空的 [Node]，而较大尺寸的测试则寥寥无几。 *)

(** 将其与 [genTreeSized'] 进行对比。 *)

(* QuickChick (treeProp genTreeSized' 5).

     ===>
       1624 : 0
       571 : 10
       564 : 12
       562 : 11
       559 : 9
       545 : 8
       539 : 14
       534 : 13
       487 : 7
       487 : 15
       437 : 16
       413 : 6
       390 : 17
       337 : 5
       334 : 1
       332 : 18
       286 : 19
       185 : 4
       179 : 20
       179 : 2
       138 : 21
       132 : 3
       87 : 22
       62 : 23
       19 : 24
       10 : 25
       6 : 26
       2 : 27

       +++ OK, passed 10000 tests
*)

(** 这样生成的微小样例少得多，因而更有可能高效地测试有趣的性质。不过，生成的
    空树仍然不少。我们能对此做些改进吗？ *)

(** **** 练习： 2 stars，标准 (genTreeSized'')

    编写一个生成器 [genTreeSized'']，使其生成更少的空树。使用 [collect] 检查
    你的结果。 *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 处理前置条件 *)

(** 在【基于性质的测试|Property-Based Testing】中，有一大类常见性质是【带前置条件的
    性质|Properties with Preconditions】。QuickChick 默认根据类型信息生成输入的
    做法对此类性质可能效率不高，尤其是那些具有【稀疏前置条件|Sparse Precondition】
    的性质（即在输入域中很少得到满足的前置条件）。 *)

Open Scope bool. Open Scope nat.

(** 考虑一个将自然数插入已排序列表的函数。 *)

Fixpoint sorted (l : list nat) :=
  match l with
  | [] => true
  | x::xs => match xs with
             | [] => true
             | y :: ys => (x <=? y) && (sorted xs)
             end
  end.

Fixpoint insert (x : nat) (l : list nat) :=
  match l with
  | [] => [x]
  | y::ys => if x <=? y then x :: l
             else y :: insert x ys
  end.

(** 我们可以用【条件性质|Conditional Property】来测试 [insert]，它使用 [==>]
    来编码蕴含： *)

Check implication.
(*

     ===> implication : bool -> Checker -> Checker
*)

(** 【蕴含|Implication】函数 [implication] 接受一个布尔值（前置条件）和一个
    [Checker]（性质的结论）；若该布尔值为真，则测试该 [Checker]，否则丢弃当前
    测试。[==>] 记法位于 [Checker_scope] 中。 *)

Open Scope Checker_scope.
Definition insert_spec (x : nat) (l : list nat) :=
  sorted l ==> sorted (insert x l).

Definition test_insert_spec :=
  forAll (choose (0,10)) (fun x =>
  forAll (listOf (choose (0,10))) (fun l =>
  insert_spec x l)).

(* QuickChick test_insert_spec.

     ===>
       QuickChecking test_insert_spec
       +++ Passed 10000 tests (17325 discards)
*)

(** 为了测试这一性质，QuickChick 会尝试生成随机整数 [x] 与列表 [l]，【检查】所
    生成的 [l] 是否已排序；若已排序，则继续检查结论；否则丢弃生成的输入并重试。

    正如我们所见，这会导致大量测试被丢弃（在本例中，被丢弃的测试约是通过测试的
    两倍），从而浪费大量 CPU 时间并降低测试效率。 *)

(** 但浪费算力还只是最小的问题！让我们用 [collect] 查看一下所生成列表长度的分布。 *)

Definition insert_spec' (x : nat) (l : list nat) :=
  collect (List.length l) (insert_spec x l).

Definition test_insert_spec' :=
  forAll (choose (0,10)) (fun x =>
  forAll (listOf (choose (0,10))) (fun l =>
  insert_spec' x l)).

(* QuickChick test_insert_spec'.

     ===>
   QuickChecking insert_spec'
   3652 : (Discarded) 7
   3582 : 0
   3568 : (Discarded) 6
   3542 : 1
   3469 : (Discarded) 5
   3200 : (Discarded) 4
   2830 : (Discarded) 3
   1842 : 2
   1606 : (Discarded) 2
   716 : 3
   248 : 4
   61 : 5
   8 : 6
   1 : 7
   +++ Passed 10000 tests (18325 discards)
*)
(** 绝大多数输入的长度都不超过 2，而更长的列表几乎全被丢弃了！

    （这也解释了你在之前的统计中可能觉得可疑的现象：随机生成的列表竟然有 1/3
    原本就是有序的！） *)

(** 处理带前置条件的性质时，常见做法是编写自定义生成器，直接生成分布良好且满足
    前置条件的随机数据。 *)

(** 例如，我们可以像这样生成元素位于 [low] 与 [high] 之间的有序列表…… *)

Fixpoint genSortedList (low high : nat) (size : nat)
             : G (list nat) :=
  match size with
  | O => ret []
  | S size' =>
    if high <? low then
      ret []
    else
      freq [ (1, ret []) ;
             (size, x <- choose (low, high);;
                    xs <- genSortedList x high size';;
                    ret (x :: xs)) ] end.

(** 我们照常使用 [size] 形参来控制所生成列表的长度。 *)

(** 若 [size] 为零，则我们只能返回始终有序的空列表。若 [size] 非零，则
    需额外检查 [high] 是否小于 [low]（若是，则同样返回空列表）。否则，我们可以
    选择生成一个 cons 单元，其头部在 [low] 与 [high] 之间生成，尾部则递归生成。 *)

(* Sample (genSortedList 0 10 10). *)

(** 最后，我们可以使用 [forAllShrink] 结合新生成器来定义性质： *)

Definition insert_spec_sorted (x : nat) :=
  forAllShrink
    (genSortedList 0 10 10)
    shrink
    (fun l => insert_spec' x l).

(** 现在长度分布看起来好多了，而且没有任何测试被丢弃！ *)

QuickChick insert_spec_sorted.
(**

     ===>
       QuickChecking insert_spec_sorted
       947 : 0
       946 : 4
       946 : 10
       938 : 6
       922 : 9
       916 : 2
       900 : 7
       899 : 3
       885 : 8
       854 : 5
       847 : 1
       +++ Passed 10000 tests (0 discards)
*)
(** 这意味着我们满意了吗？ *)

(** **** 练习： 5 stars，标准，可选 (uniform_sorted)

    使用 [collect]，检查生成元素位于 0 到 5 之间的有序列表时，不同【数字】在所
    生成列表中出现的频率是否均匀。

    若不均匀，请查明原因。然后编写另一个生成器，使其达到更均匀的分布（同时保持
    长度分布的均匀性）。 *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 另一个前置条件：二叉搜索树 *)

(** 作为本章的结尾，我们来看【二叉搜索树|Binary Search Tree】。

    谓词 [isBST] 刻画了元素位于 [low] 与 [high] 之间的二叉搜索树。 *)

Fixpoint isBST (low high: nat) (t : Tree nat) :=
  match t with
  | Leaf => true
  | Node x l r => (low <? x) && (x <? high)
                  && (isBST low x l) && (isBST x high r)
  end.

(** 下面是一个（可能有缺陷的？）二叉搜索树插入函数。 *)

Fixpoint insertBST (x : nat) (t : Tree nat) :=
  match t with
  | Leaf => Node x Leaf Leaf
  | Node x' l r => if x <? x' then Node x' (insertBST x l) r
                   else Node x' l (insertBST x r)
  end.

(** 我们预期，若将一个位于边界 [low] 与 [high] 之间的元素插入一棵二叉搜索树，
    则结果仍是一棵二叉搜索树。 *)

Definition insertBST_spec (low high : nat) (x : nat) (t : Tree nat) :=
  (low <? x) ==>
  (x <? high) ==>
  (isBST low high t) ==>
  isBST low high (insertBST x t).

(* QuickChick insertBST_spec.

    ===>
      QuickChecking insertBST_spec
      0
      5
      4
      Node (4) (Leaf) (Leaf)
      *** Failed after 85 tests and 1 shrinks. (1274 discards)
*)

(** 可以看出，当向具有相同载荷的 [Node] 插入元素时存在错误：若该元素已存在于
    二叉搜索树中，我们不应当改变它。 *)

(** 然而我们浪费了太多测试开销。实际上，若我们修复这个错误…… *)

Fixpoint insertBST' (x : nat) (t : Tree nat) :=
  match t with
  | Leaf => Node x Leaf Leaf
  | Node x' l r => if x <? x' then Node x' (insertBST' x l) r
                   else if x' <? x then Node x' l (insertBST' x r)
                   else t
  end.

Definition insertBST_spec' (low high : nat) (x : nat) (t : Tree nat) :=
  (low <? x) ==> (x <? high) ==> (isBST low high t) ==>
  isBST low high (insertBST' x t).

(** ……再试一次…… *)

(* QuickChick insertBST_spec'.

     ===>
     QuickChecking insertBST_spec'
     *** Gave up! Passed only 1281 tests
     Discarded: 20000
*)
(** ……我们会发现有 90%% 的测试被丢弃了。 *)

(** **** 练习： 4 stars，标准 (gen_bst)

    编写一个直接生成二叉搜索树的生成器，使你能够运行 10000 次测试且丢弃数为 0。 *)

(* 在这里填写

    [] *)

(* 2026-12-11 18:12 *)
