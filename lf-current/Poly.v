(** * Poly: 多态与高阶函数 *)

(* 最后提醒：请勿将习题解答放在可以公开访问的地方，谢谢！ *)

(* Suppress some annoying warnings from Rocq: *)
Set Warnings "-notation-overridden".
From LF Require Export Lists.

(* ################################################################# *)
(** * 多态 *)

(** 在本章中，我们会继续发展函数式编程的基本概念。
    其中最关键的新概念是【多态|Polymorphism】（在所处理的数据类型上抽象出函数）
    和【高阶函数|Higher-Order Function】（函数作为数据）。
    我们从多态开始。 *)

(* ================================================================= *)
(** ** 多态列表 *)

(** 在上一章中，我们使用了只包含数的列表。
    但有趣的程序还需要处理其它元素类型的列表，
    如字符串列表、布尔值列表、列表的列表等等。
    我们【可以】分别为它们定义新的归纳数据类型，例如... *)

Inductive boollist : Type :=
  | bool_nil
  | bool_cons (b : bool) (l : boollist).

(** ...不过这样很快就会变得乏味。
    部分原因在于我们必须为每种数据类型都定义不同的构造子。
    更主要的原因是，我们必须为每种数据类型重新定义一遍所有的列表处理函数
    （ [length]、[rev] 等）以及它们所有的性质（[rev_length]、[app_assoc] 等）。 *)

(** 为避免这些重复，Rocq 支持定义【多态|Polymorphism】归纳类型。
    例如，以下就是【多态列表|Polymorphic List】数据类型。 *)

Inductive list (X:Type) : Type :=
  | nil
  | cons (x : X) (l : list X).

(** 这和上一章中 [natlist] 的定义基本一样，只是有几处不同。
    [cons] 构造子的 [nat] 参数换成了任意的类型 [X]，
    函数头的第一行添加了 [X] 的绑定，
    而构造子类型中的 [natlist] 则换成了 [list X]。
    （我们可以重用构造子名 [nil] 和 [cons]，
    因为之前定义的 [natlist] 在当前作用之外的一个 [Module] 中。）

    [list] 本身又是什么类型？一种不错的思路就是把 [list] 当做从 [Type]
    类型到 [Inductive] 归纳定义的【函数】；或者换种更简明的思路，即 [list]
    是个从 [Type] 类型到 [Type] 类型的函数。
    对于任何特定的类型 [X]，
    类型 [list X] 是一个 [Inductive] 归纳定义的，元素类型为 [X] 的列表的集合。 *)


Check list : Type -> Type.

(** [list] 的定义中的参数 [X] 会自动成为构造子 [nil] 和 [cons] 的参数。
    因此 [nil] 和 [cons] 在这里是多态的构造子；
    现在我们调用它们的时候必须要提供一个参数，就是它们要构造的列表的具体类型。
    例如，[nil nat] 是类型为 [nat] 的空列表。 *)

Check (nil nat) : list nat.

(** 与此类似，[cons nat] 将类型为 [nat] 的元素添加到类型为
    [list nat] 的列表中。以下示例构造了一个只包含自然数 3 的列表： *)

Check (cons nat 3 (nil nat)) : list nat.

(** [nil] 的类型会是什么呢？也许我们可以根据定义说它是 [list X]，
    不过这样它就不是接受 [X] 返回 [list] 的函数了。再提出一种：[Type -> list X]
    并没有解释 [X] 是什么，[(X : Type) -> list X] 则比较接近。
    Rocq 对这种情况的记法为 [forall X : Type, list X]： *)

Check nil : forall X : Type, list X.

(** 类似地，定义中 [cons] 的类型看起来像 [X -> list X -> list X]。
    然而以上述约定来解释 [X] 的含义则可以得到类型
    [forall X, X -> list X -> list X]。 *)

Check cons : forall X : Type, X -> list X -> list X.

(** （关于记法的附注：在 [.v] 文件中，量词「forall」会写成字母的形式。
    而在生成的 HTML 和一些设置了显示控制的 IDE 中，[forall]
    通常会渲染成一般的「倒 A」数学符号，虽然你偶尔还是会看到英文拼写的
    「forall」。这只是排版上的效果，它们的含义没有任何区别。） *)

(** 如果在每次使用列表构造子时，都要为它提供类型参数，那样会很麻烦。
    不过我们很快就会看到如何省去这种麻烦。 *)

Check (cons nat 2 (cons nat 1 (nil nat)))
      : list nat.

(** 现在我们可以回过头来定义之前写下的列表处理函数的多态版本了。
    例如 [repeat]：*)

Fixpoint repeat (X : Type) (x : X) (count : nat) : list X :=
  match count with
  | 0 => nil X
  | S count' => cons X x (repeat X x count')
  end.

(** 同 [nil] 与 [cons] 一样，我们可以通过将 [repeat]
    应用到一个类型、一个该类型的元素以及一个数字来使用它： *)

Example test_repeat1 :
  repeat nat 4 2 = cons nat 4 (cons nat 4 (nil nat)).
Proof. reflexivity. Qed.

(** 要用 [repeat] 构造其它种类的列表，
    我们只需通过对应类型的参数将它实例化即可： *)

Example test_repeat2 :
  repeat bool false 1 = cons bool false (nil bool).
Proof. reflexivity. Qed.

(** **** Exercise: 2 stars, standard, optional (mumble_grumble)

    考虑以下两个归纳定义的类型： *)

Module MumbleGrumble.

Inductive mumble : Type :=
  | a
  | b (x : mumble) (y : nat)
  | c.

Inductive grumble (X:Type) : Type :=
  | d (m : mumble)
  | e (x : X).

(** 对于某个类型 [X]，以下哪些是 [grumble X] 良定义的元素？
    （在各选项后填「是」或「否」。）
      - [d (b a 5)]
      - [d mumble (b a 5)]
      - [d bool (b a 5)]
      - [e bool true]
      - [e mumble (b c 0)]
      - [e bool (b c 0)]
      - [c]  *)
(* FILL IN HERE *)
End MumbleGrumble.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 类型标注的推断 *)

(** 我们再写一遍 [repeat] 的定义，不过这次不指定任何参数的类型。
    Rocq 还会接受它么？ *)

Fixpoint repeat' X x count : list X :=
  match count with
  | 0        => nil X
  | S count' => cons X x (repeat' X x count')
  end.

(** 确实会。我们来看看 Rocq 赋予了 [repeat'] 什么类型： *)

Check repeat'
  : forall X : Type, X -> nat -> list X.
Check repeat
  : forall X : Type, X -> nat -> list X.

(** 它与 [repeat] 的类型完全一致。Rocq 可以使用【类型推断】
    基于它们的使用方式来推出 [X]、[x] 和 [count] 一定是什么类型。
    例如，由于 [X] 是作为 [cons] 的参数使用的，因此它必定是个 [Type] 类型，
    因为 [cons] 期望一个 [Type] 作为其第一个参数；
    而用 [0] 和 [S] 来匹配 [count] 意味着它必须是个 [nat]，诸如此类。

    这种强大的功能意味着：我们不必总是在任何地方
    都显式地写出类型标注。不过，显式类型标注对于文档
    和完整性检查来说仍然非常有用，因此我们仍会继续使用它。
    在代码中使用类型标注时，你应当把握好一个度：
    太多会导致混乱并分散注意力，
    太少则会迫使读者为理解你的代码而在大脑中进行类型推断。 *)

(* ----------------------------------------------------------------- *)
(** *** 类型参数的推断 *)

(** 要使用多态函数，我们需要为其参数再额外传入一个或更多类型。
    例如，前面 [repeat] 函数体中的递归调用必须传递类型 [X]。
    不过由于 [repeat] 的第二个参数为 [X] 类型的元素，第一个参数明显只能是 [X]，
    既然如此，我们何必显式地写出它呢？

    幸运的是，Rocq 允许我们避免这种冗余。
    在任何我们可以写类型参数的地方，都可以将类型参数写为「洞」[_]。
    这等于在说：「请 Rocq 自行找出这里应该填什么。」
    更确切地说，当 Rocq 遇到 [_] 时，它会尝试【统一】所有的局部变量信息，
    包括函数应当应用到的类型，其它参数的类型，以及应用函数的语境中期望的类型，
    以此来确定 [_] 处应当填入的具体类型。

    这听起来很像类型标注推断。实际上，这两个过程依赖于同样的底层机制。
    除了简单地忽略函数中某些参数的类型：

      repeat' X x count : list X :=

    我们还可以将类型换成洞：

      repeat' (X : _) (x : _) (count : _) : list X :=

    以此来告诉 Rocq 要尝试推断出缺少的信息。

    通过使用洞，[repeat] 函数可以写成如下形式： *)

Fixpoint repeat'' X x count : list X :=
  match count with
  | 0        => nil _
  | S count' => cons _ x (repeat'' _ x count')
  end.

(** 在此例中，我们写出的 [_] 并没有省略多少 [X]。
    然而在很多情况下，这对减少击键次数和提高可读性还是很有效的。
    例如，假设我们要写下一个包含数字 [1]、[2] 和 [3] 的列表，
    此时不必写成这样： *)

Definition list123 :=
  cons nat 1 (cons nat 2 (cons nat 3 (nil nat))).

(** ...we can use holes to write this: *)

Definition list123' :=
  cons _ 1 (cons _ 2 (cons _ 3 (nil _))).

(* ----------------------------------------------------------------- *)
(** *** 隐式参数 *)

(** 我们甚至可以通过告诉 Rocq 【总是】推断给定函数的类型参数，
    来在大多数情况下直接避免写 [_]。

    [Arguments] 指令用于指定函数或构造子的名字并列出其参数名，
    花括号中的任何参数都会当作隐式参数。
    （如果定义中的某个参数没有名字，
    那么它可以用通配模式 [_] 来标记。这种情况常见于构造子中。） *)

Arguments nil {X}.
Arguments cons {X}.
Arguments repeat {X}.

(** 现在我们完全不用提供类型参数了： *)

Definition list123'' := cons 1 (cons 2 (cons 3 nil)).

(** 此外，我们还可以在定义函数时就声明隐式参数。
    只需要将某个参数两边的圆括号换成花括号。例如： *)

Fixpoint repeat''' {X : Type} (x : X) (count : nat) : list X :=
  match count with
  | 0        => nil
  | S count' => cons x (repeat''' x count')
  end.

(** （注意我们现在甚至不必在 [repeat'''] 的递归调用中提供类型参数了。
      实际上提供了反而是无效的，因为 Rocq 并不想要它。） *)

(** 我们会尽可能使用最后一种风格，不过还会继续在 [Inductive] 构造子中使用显式的
    [Argument] 声明。原因在于如果将归纳类型的形参标为隐式的话，
    不仅构造子的类型会变成隐式的，类型本身也会变成隐式的。
    例如，考虑以下 [list] 类型的另一种定义： *)

Inductive list' {X:Type} : Type :=
  | nil'
  | cons' (x : X) (l : list').

(** [X] 被声明为对包括 [list'] 本身在内的【整个】归纳定义都是隐式的。
    因此现在无论我们谈论的是数字列表、布尔值列表还是其它任何列表，
    都只能写 [list']，而非 [list' nat] 或 [list' bool] 等等。
    这就有点过头了。 *)

(** 作为本节的收尾，我们为新的多态列表重新实现几个其它的标准列表函数... *)

Fixpoint app {X : Type} (l1 l2 : list X) : list X :=
  match l1 with
  | nil      => l2
  | cons h t => cons h (app t l2)
  end.

Fixpoint rev {X:Type} (l:list X) : list X :=
  match l with
  | nil      => nil
  | cons h t => app (rev t) (cons h nil)
  end.

Fixpoint length {X : Type} (l : list X) : nat :=
  match l with
  | nil => 0
  | cons _ l' => S (length l')
  end.

Example test_rev1 :
  rev (cons 1 (cons 2 nil)) = (cons 2 (cons 1 nil)).
Proof. reflexivity. Qed.

Example test_rev2:
  rev (cons true nil) = cons true nil.
Proof. reflexivity. Qed.

Example test_length1: length (cons 1 (cons 2 (cons 3 nil))) = 3.
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** *** 显式提供类型参数 *)

(** 将参数声明为隐式的会有个小问题：
    Rocq 偶尔会没有足够的局部信息来确定类型参数。
    此时，我们需要告诉 Rocq 这次我们会显示地给出参数。
    例如，假设我们写了如下定义： *)

Fail Definition mynil := nil.

(** （[Definition] 前面的 [Fail] 限定符可用于【任何】指令，
    它的作用是确保该指令在执行时确实会失败。
    如果该指令失败了，Rocq 就会打印出相应的错误信息，
    不过之后会继续处理文件中剩下的部分。）

    在这里，Rocq 给出了一条错误信息，因为它不知道应该为 [nil] 提供何种类型。
    我们可以为它提供个显式的类型声明来帮助它，
    这样 Rocq 在「应用」[nil] 时就有更多可用的信息了： *)

Definition mynil : list nat := nil.

(** Alternatively, we can disable the implicit argument to [nil] by
    prefixing the function name with [@]. This allows us to apply [@nil]
    _explicitly_ to an appropriate type. *)

(** 此外，我们还可以在 [nil] 的函数名前加上前缀 [@] 来禁止隐式参数。
    这能让我们将 [@nil] 【显式】应用到对应的类型上。 *)

Check @nil : forall X : Type, list X.

Definition mynil' := @nil nat.

(** （注意，我们不能在这里省略 [@] 而只写 [nil nat]。
    上面的「【隐式参数|Implicit Arguments】」声明意味着
    [nil nat] 现在会被 Rocq 解释为 [@nil ?X nat]，
    其中 [?X] 是某个未知类型，应当由
    「【隐式参数合成|Implicit Argument Synthesis】」来填充。） *)
Fail Check (nil nat).

(** 使用参数推断和隐式参数，我们可以为列表定义和前面一样的简便记法。
    由于我们让构造子的类型参数变成了隐式的，
    因此 Rocq 就知道在我们使用该记法时自动推断它们了。 *)

Notation "x :: y" := (cons x y)
                     (at level 60, right associativity).
Notation "[ ]" := nil.
Notation "[ x ; .. ; y ]" := (cons x .. (cons y []) ..).
Notation "x ++ y" := (app x y)
                     (at level 60, right associativity).

(** 现在列表就能写成我们希望的方式了： *)

Definition list123''' := [1; 2; 3].

(* ----------------------------------------------------------------- *)
(** *** 练习 *)

(** **** Exercise: 2 stars, standard (poly_exercises)

    下面是一些简单的练习，和 [Lists] 一章中的一样。
    为了实践多态，请完成下面的证明。 *)

Theorem app_nil_r : forall (X : Type), forall l : list X,
  l ++ [] = l.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem app_assoc : forall A (l m n : list A),
  l ++ m ++ n = (l ++ m) ++ n.
Proof.
  (* FILL IN HERE *) Admitted.

Lemma app_length : forall (X : Type) (l1 l2 : list X),
  length (l1 ++ l2) = length l1 + length l2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (more_poly_exercises)

    这儿有些更有趣的东西... *)

Theorem rev_app_distr: forall X (l1 l2 : list X),
  rev (l1 ++ l2) = rev l2 ++ rev l1.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem rev_involutive : forall X : Type, forall l : list X,
  rev (rev l) = l.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 多态序对 *)

(** 按照相同的模式，我们在上一章中给出的数值序对的定义可被推广为
    【多态序对|Polymorphic Pairs】，它通常叫做【积|Products】： *)

Inductive prod (X Y : Type) : Type :=
| pair (x : X) (y : Y).

Arguments pair {X} {Y}.

(** 和列表一样，我们也可以将类型参数定义成隐式的，
    并以此定义类似的具体记法： *)

Notation "( x , y )" := (pair x y).

(** 我们也可以使用 [Notation] 来定义标准的【积类型|Product Types】
    （即序对的类型）记法： *)

Notation "X * Y" := (prod X Y) : type_scope.

(** （标注 [: type_scope] 会告诉 Rocq 该缩写只能在解析类型而非表达式时使用。
      这避免了与乘法符号的冲突。) *)

(** 一开始会很容易混淆 [(x,y)] 和 [X*Y]。不过要记住 [(x,y)]
    是一个【值】，它由两个其它的值构造得来；而 [X*Y] 是一个【类型】，
    它由两个其它的类型构造得来。如果 [x] 的类型为 [X] 而 [y] 的类型为 [Y]，
    那么 [(x,y)] 的类型就是 [X*Y]。 *)

(** 【第一元|first】和【第二元|second）】的【投影函数|Projection Functions】
    现在看起来和其它函数式编程语言中的很像了： *)

Definition fst {X Y : Type} (p : X * Y) : X :=
  match p with
  | (x, y) => x
  end.

Definition snd {X Y : Type} (p : X * Y) : Y :=
  match p with
  | (x, y) => y
  end.

(** 以下函数接受两个列表，并将它们结合成一个序对的列表。
    在其它函数式语言中，它通常被称作 [zip]。我们为了与 Rocq 的标准库保持一致，
    将它命名为 [combine]。*)

Fixpoint combine {X Y : Type} (lx : list X) (ly : list Y)
           : list (X*Y) :=
  match lx, ly with
  | [], _ => []
  | _, [] => []
  | x :: tx, y :: ty => (x, y) :: (combine tx ty)
  end.

(** **** Exercise: 1 star, standard, optional (combine_checks)

    请尝试在纸上回答以下问题并在 Rocq 中检验你的解答：
    - [combine] 的类型是什么？（即 [Check @combine] 会打印出什么？）
    - 以下指令会打印出什么？

        Compute (combine [1;2] [false;false;true;true]).
*)
(** [] *)

(** **** Exercise: 2 stars, standard, especially useful (split)

    函数 [split] 是 [combine] 的平【右逆|Right Inverse】：
    它接受一个序对的列表并返回一个列表的序对。
    在很多函数式语言中，它被称作 [unzip]。

    请在下面完成 [split] 的定义，确保它能够通过给定的单元测试。 *)

Fixpoint split {X Y : Type} (l : list (X*Y)) : (list X) * (list Y)
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example test_split:
  split [(1,false);(2,false)] = ([1;2],[false;false]).
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 多态可选 *)

(** 最后一种要介绍的多态类型是【多态可选|Polymorphic Options】,
    它推广了上一章中的 [natoption]。
    （由于我们之后要用标准库中定义的 [option] 版本，
    因此这里的定义我们把它放在模块中。）
    定义如下： *)

Module OptionPlayground.

Inductive option (X:Type) : Type :=
  | Some (x : X)
  | None.

Arguments Some {X}.
Arguments None {X}.

End OptionPlayground.

(** 现在我们可以重写 [nth_error] 函数来让它适用于任何类型的列表了。 *)

Fixpoint nth_error {X : Type} (l : list X) (n : nat)
                   : option X :=
  match l with
  | nil => None
  | a :: l' => match n with
               | O => Some a
               | S n' => nth_error l' n'
               end
  end.

Example test_nth_error1 : nth_error [4;5;6;7] 0 = Some 4.
Proof. reflexivity. Qed.
Example test_nth_error2 : nth_error [[1];[2]] 1 = Some [2].
Proof. reflexivity. Qed.
Example test_nth_error3 : nth_error [true] 2 = None.
Proof. reflexivity. Qed.

(** **** Exercise: 1 star, standard, optional (hd_error_poly)

    请完成上一章中 [hd_error] 的多态定义，确保它能通过下方的单元测试。 *)

Definition hd_error {X : Type} (l : list X) : option X
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 再次强调，要强制将隐式参数转为显式参数，我们可以在函数名前使用 [@]。 *)

Check @hd_error : forall X : Type, list X -> option X.

Example test_hd_error1 : hd_error [1;2] = Some 1.
 (* FILL IN HERE *) Admitted.
Example test_hd_error2 : hd_error  [[1];[2]]  = Some [1].
 (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 函数作为数据 *)

(** 和大部分现代编程语言一样，特别是「函数式」的语言，
    包括 OCaml、Haskell、Racket、Scala、Clojure 等，
    Rocq 也将函数当作「【一等公民|First-Class Citizens】」。
    这意味着可以将函数作为参数传入其它函数、作为结果返回，
    以及存储在数据结构中等等。 *)

(* ================================================================= *)
(** ** 高阶函数 *)

(** 用于操作其它函数的函数通常叫做【高阶函数|Higher-Order】。以下是简单的示例： *)

Definition doit3times {X : Type} (f : X -> X) (n : X) : X :=
  f (f (f n)).

(** 这里的参数 [f] 本身也是个（从 [X] 到 [X] 的）函数，
    [doit3times] 的函数体将 [f] 对某个值 [n] 应用三次。 *)

Check @doit3times : forall X : Type, (X -> X) -> X -> X.

Example test_doit3times: doit3times minustwo 9 = 3.
Proof. reflexivity. Qed.

Example test_doit3times': doit3times negb true = false.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** Filter 过滤器 *)

(** 下面是个更有用的高阶函数。
    它接受一个元素类型为 [X] 的列表和一个 [X] 的谓词
    （即一个从 [X] 到 [bool] 的函数）。
    然后「过滤」此列表并返回一个新列表，
    其中仅包含对该谓词返回 [true] 的元素。 *)

Fixpoint filter {X : Type} (test : X->bool) (l : list X) : list X :=
  match l with
  | [] => []
  | h :: t =>
    if test h then h :: (filter test t)
    else filter test t
  end.

(** 例如，如果我们将 [filter] 应用到谓词 [evenb] 和一个数值列表 [l]
    上，那么它就会返回一个只包含 [l] 中偶数的列表。 *)

Example test_filter1: filter even [1;2;3;4] = [2;4].
Proof. reflexivity. Qed.

Definition length_is_1 {X : Type} (l : list X) : bool :=
  (length l) =? 1.

Example test_filter2:
    filter length_is_1
           [ [1; 2]; [3]; [4]; [5;6;7]; []; [8] ]
  = [ [3]; [4]; [8] ].
Proof. reflexivity. Qed.

(** 我们可以使用 [filter] 给出 [Lists] 中 [countoddmembers]
    函数的简洁的版本。 *)

Definition countoddmembers' (l : list nat) : nat :=
  length (filter odd l).

Example test_countoddmembers'1:   countoddmembers' [1;0;3;1;4;5] = 4.
Proof. reflexivity. Qed.
Example test_countoddmembers'2:   countoddmembers' [0;2;4] = 0.
Proof. reflexivity. Qed.
Example test_countoddmembers'3:   countoddmembers' nil = 0.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** 匿名函数 *)

(** 在上面这个示例中，我们不得不定义一个名为 [length_is_1] 的函数，
    以便让它能够作为参数传入到 [filter] 中。
    因为该函数可能再也用不到了，这有点令人沮丧。
    我们经常需要传入「一次性」的函数作为参数，之后不会再用，
    而为每个函数取名是十分无聊的。

    幸运的是，有一种更好的方法。
    我们可以按需随时构造函数而不必在顶层中声明它或给它取名。 *)

Example test_anon_fun':
  doit3times (fun n => n * n) 2 = 256.
Proof. reflexivity. Qed.

(** 表达式 [(fun n => n * n)] 可读作「一个给定 [n] 并返回 [n * n] 的函数。」 *)

(** 以下为使用匿名函数重写的 [filter] 示例：*)

Example test_filter2':
    filter (fun l => (length l) =? 1)
           [ [1; 2]; [3]; [4]; [5;6;7]; []; [8] ]
  = [ [3]; [4]; [8] ].
Proof. reflexivity. Qed.

(** **** Exercise: 2 stars, standard (filter_even_gt7)

    使用 [filter]（而非 [Fixpoint]）来编写 Rocq 函数 [filter_even_gt7]，
    它接受一个自然数列表作为输入，返回一个只包含大于 [7] 的偶数的列表。 *)

Definition filter_even_gt7 (l : list nat) : list nat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example test_filter_even_gt7_1 :
  filter_even_gt7 [1;2;6;9;10;3;12;8] = [10;12;8].
 (* FILL IN HERE *) Admitted.

Example test_filter_even_gt7_2 :
  filter_even_gt7 [5;2;6;19;129] = [].
 (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (partition)

    使用 [filter] 编写一个 Rocq 函数 [partition]，
   给定一个集合 [X]、一个类型为 [X -> bool] 的断言和一个 [list X]，
   [partition] 应当返回一个列表的序对。
   该序对的第一个成员为包含原始列表中满足该测试的子列表，
   而第二个成员为包含不满足该测试的元素的子列表。
   两个子列表中元素的顺序应当与它们在原始列表中的顺序相同。 *)

Definition partition {X : Type}
                     (test : X -> bool)
                     (l : list X)
                   : list X * list X
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example test_partition1: partition odd [1;2;3;4;5] = ([1;3;5], [2;4]).
(* FILL IN HERE *) Admitted.
Example test_partition2: partition (fun x => false) [5;9;0] = ([], [5;9;0]).
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** Map 映射 *)

(** 另一个方便的高阶函数叫做 [map]。 *)

Fixpoint map {X Y : Type} (f : X->Y) (l : list X) : list Y :=
  match l with
  | []     => []
  | h :: t => (f h) :: (map f t)
  end.

(** 它接受一个函数 [f] 和一个列表 [ l = [n1, n2, n3, ...] ]
    并返回列表 [ [f n1, f n2, f n3,...] ]，其中 [f] 可分别应用于 [l]
    中的每一个元素。例如： *)

Example test_map1: map (fun x => plus 3 x) [2;0;2] = [5;3;5].
Proof. reflexivity. Qed.

(** 输入列表和输出列表的元素类型不必相同，
    因为 [map] 会接受【两个】类型参数 [X] 和 [Y]，
    因此它可以应用到一个数值的列表和一个从数值到布尔值的函数，
    并产生一个布尔值列表： *)

Example test_map2:
  map odd [2;1;2;5] = [false;true;false;true].
Proof. reflexivity. Qed.

(** 它甚至可以应用到一个数值的列表，
    和一个从数值到布尔值【列表】的函数，并产生一个布尔值的【列表的列表】： *)

Example test_map3:
    map (fun n => [even n;odd n]) [2;1;2;5]
  = [[true;false];[false;true];[true;false];[false;true]].
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** *** 练习 *)

(** **** Exercise: 3 stars, standard (map_rev)

    请证明 [map] 和 [rev] 可交换。（提示：你可能需要定义一个辅助引理。） *)

Theorem map_rev : forall (X Y : Type) (f : X -> Y) (l : list X),
  map f (rev l) = rev (map f l).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, especially useful (flat_map)

    函数 [map] 通过一个类型为 [X -> Y] 的函数将 [list X] 映射到 [list Y]。
    我们可以定义一个类似的函数 [flat_map]，它通过一个类型为 [X -> list Y]
    的函数 [f] 将 [list X] 映射到 [list Y]。你的定义应当可以「压扁」[f]
    的结果，就像这样：

        flat_map (fun n => [n;n+1;n+2]) [1;5;10]
      = [1; 2; 3; 5; 6; 7; 10; 11; 12].
*)

Fixpoint flat_map {X Y: Type} (f: X -> list Y) (l: list X)
                   : list Y
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example test_flat_map1:
  flat_map (fun n => [n;n;n]) [1;5;4]
  = [1; 1; 1; 5; 5; 5; 4; 4; 4].
 (* FILL IN HERE *) Admitted.
(** [] *)

(** [map] 这个函数不止对列表有意义，以下是一个在 [option] 上的 [map]：*)

Definition option_map {X Y : Type} (f : X -> Y) (xo : option X)
                      : option Y :=
  match xo with
  | None => None
  | Some x => Some (f x)
  end.

(** **** Exercise: 2 stars, standard, optional (implicit_args)

    [filter] 和 [map] 的定义和应用在很多地方使用了隐式参数。
    请将隐式参数外层的花括号替换为圆括号，
    然后在必要的地方补充显式类型形参，并用 Rocq 检查你做的是否正确。
    （本练习并不会打分，你可以在本文件的【副本】中做它，之后丢掉即可。）
*)
(** [] *)

(* ================================================================= *)
(** ** Fold 折叠 *)

(** 一个更加强大的高阶函数叫做 [fold]。本函数启发自「[reduce] 归约」
    操作，它是 Google 的 map/reduce 分布式编程框架的核心。 *)

Fixpoint fold {X Y: Type} (f : X -> Y -> Y) (l : list X) (b : Y)
                         : Y :=
  match l with
  | nil => b
  | h :: t => f h (fold f t b)
  end.

(** 直观上来说，[fold] 操作的行为就是将给定的二元操作符 [f]
    插入到给定列表的每一对元素之间。例如，[ fold plus [1;2;3;4] ]
    直观上的意思是 [1+2+3+4]。为了让它更精确，我们还需要一个「起始元素」
    作为 [f] 初始的第二个输入。因此，例如

       fold plus [1;2;3;4] 0

    会产生

       1 + (2 + (3 + (4 + 0))).
*)

Example fold_example1 :
  fold andb [true;true;false;true] true = false.
Proof. reflexivity. Qed.

Example fold_example2 :
  fold mult [1;2;3;4] 1 = 24.
Proof. reflexivity. Qed.

Example fold_example3 :
  fold app  [[1];[];[2;3];[4]] [] = [1;2;3;4].
Proof. reflexivity. Qed.

Example foldexample4 :
  fold (fun l n => length l + n) [[1];[];[2;3;2];[4]] 0 = 5.
Proof. reflexivity. Qed.

(** **** Exercise: 1 star, standard, optional (fold_types_different)

    我们观察到 [fold] 由 [X] 和 [Y] 这【两个】类型变量参数化，形参 [f]
    则是个接受 [X] 和 [Y] 并返回 [Y] 的二元操作符。上面的 [foldexample4]
    示例展示了一个有用的 [X] 和 [Y] 不同的实例。你能想出一种 [X] 和
    [Y] 不同时的应用情景吗？ *)

(* FILL IN HERE

    [] *)

(* ================================================================= *)
(** ** 用函数构造函数 *)

(** 目前我们讨论过的大部分高阶函数都是接受函数作为参数的。
    现在我们来看一些将函数作为其它函数的结果【返回】的示例。
    首先，下面是一个接受值 [x]（由某个类型 [X] 刻画）的函数，
    它返回一个从 [nat] 到 [X] 的函数；
    这个函数被调用时总是产生 [x] 并忽略其 [nat] 参数。 *)

Definition constfun {X : Type} (x : X) : nat -> X :=
  fun (k:nat) => x.

Definition ftrue := constfun true.

Example constfun_example1 : ftrue 0 = true.
Proof. reflexivity. Qed.

Example constfun_example2 : (constfun 5) 99 = 5.
Proof. reflexivity. Qed.

(** 实际上，我们已经见过的多参函数也是将函数作为数据传入的示例。
    为了理解为什么，请回想 [plus] 的类型。 *)

Check plus : nat -> nat -> nat.

Definition plus3 := plus 3.
Check plus3 : nat -> nat.

Example test_plus3 :    plus3 4 = 7.
Proof. reflexivity. Qed.
Example test_plus3' :   doit3times plus3 0 = 9.
Proof. reflexivity. Qed.
Example test_plus3'' :  doit3times (plus 3) 0 = 9.
Proof. reflexivity. Qed.

(** 与此类似，我们也可以写： *)
Definition fold_plus :=
  fold plus.

Check fold_plus : list nat -> nat -> nat.

(** 这里发生的事情称为【部分应用|Partial Application】。
    在 Rocq 中，类型构造子 [->] 是「【右结合|Right-Associative】」的，
    这意味着像 [A -> B -> C] 这样的函数类型会被解析为 [A -> (B -> C)]，
    也就是「从 A 到从 B 到 C 的函数」。

    我们可以不把 [fold] 看成一个三参数函数，而是把它看成一个单参数函数，它会：

    1. 接受一个类型为 [X -> Y -> Y] 的参数 [f]
    2. 返回一个类型为 [list X -> Y -> Y]、且「记住」[f] 的函数

    当我们写 [fold plus] 时，我们是在将 [fold] 的第一个参数 [plus] 传给它，
    并得到一个特化的函数，该函数可以对任意数字列表的元素求和。
    这个新函数仍然期待另外两个参数：一个列表和一个起始值。 *)

(* ################################################################# *)
(** * 附加练习 *)

Module Exercises.

(** **** Exercise: 2 stars, standard (fold_length)

    列表的很多通用函数都可以通过 [fold] 来实现。例如，下面是
    [length] 的另一种实现： *)

Definition fold_length {X : Type} (l : list X) : nat :=
  fold (fun _ n => S n) l 0.

Example test_fold_length1 : fold_length [4;7;0] = 3.
Proof. reflexivity. Qed.

(** 请证明 [fold_length] 的正确性。

    提示：你最终可能会遇到这样的情况：你觉得 [simpl] 应该能够简化 [fold_length]，
    但它什么也不做。在这种情况下，你可以使用 [unfold] 策略，在化简之前内联函数的
    定义，例如 [unfold fold_length. simpl.]。这个策略会在下一章中进一步讨论。 *)

Theorem fold_length_correct : forall X (l : list X),
  fold_length l = length l.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (fold_map)

    我们也可以用 [fold] 来定义 [map]。请完成下面的 [fold_map]。 *)

Definition fold_map {X Y: Type} (f: X -> Y) (l: list X) : list Y
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 在 Rocq 中写出 [fold_map_correct] 来陈述 [fold_map] 是正确的，然后证明它。
    （提示：再次提醒，在用 [simpl] 化简前记得先用 [unfold] 展开。） *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_fold_map : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, advanced (currying)

    类型 [X -> Y -> Z] 可以理解为描述这样的函数：它接受两个参数，
    一个类型为 [X]，另一个类型为 [Y]，并返回一个类型为 [Z] 的输出。
    回想我们关于部分应用的讨论，这个类型在加上完整括号时会写作 [X -> (Y -> Z)]。
    换句话说，如果我们有 [f : X -> Y -> Z]，并给 [f] 一个类型为 [X] 的输入，
    它就会给我们一个类型为 [Y -> Z] 的函数作为输出。
    如果我们再给那个函数一个类型为 [Y] 的输入，它就会返回一个类型为 [Z] 的输出。
    换句话说，Rocq 中的每个函数都只接受一个输入，
    但有些函数会返回一个函数作为输出。
    这正是部分应用得以成立的原因，正如我们上面在 [plus3] 中看到的那样。

    相比之下，类型为 [X * Y -> Z] 的函数，在加上完整括号时写作 [(X * Y) -> Z]，
    它要求其唯一输入是一个序对。两个参数必须一次性给出；不存在部分应用的可能。

    可以在这两种类型之间转换函数。从 [X * Y -> Z] 转换到 [X -> Y -> Z]
    称为【柯里化|Currying】，这是为了纪念逻辑学家 Haskell Curry。
    从 [X -> Y -> Z] 转换到 [X * Y -> Z] 称为【反柯里化|Uncurrying】。  *)

(** 我们可以如下定义柯里化： *)

Definition prod_curry {X Y Z : Type}
  (f : X * Y -> Z) (x : X) (y : Y) : Z := f (x, y).

(** 作为练习，请定义它的反函数 [prod_uncurry]，
    然后在下面证明它们确实互为反函数的定理。 *)

Definition prod_uncurry {X Y Z : Type}
  (f : X -> Y -> Z) (p : X * Y) : Z
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 举一个柯里化用途的（平凡的）示例，我们可以用它来缩短之前看到的一个示例： *)

Example test_map1': map (plus 3) [2;0;2] = [5;3;5].
Proof. reflexivity. Qed.

(** 思考练习：在运行以下指令之前，你能计算出 [prod_curry] 和 [prod_uncurry]
    的类型吗？ *)

Check @prod_curry.
Check @prod_uncurry.

Theorem uncurry_curry : forall (X Y Z : Type)
                        (f : X -> Y -> Z)
                        x y,
  prod_curry (prod_uncurry f) x y = f x y.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem curry_uncurry : forall (X Y Z : Type)
                        (f : (X * Y) -> Z) (p : X * Y),
  prod_uncurry (prod_curry f) p = f p.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, advanced, optional (nth_error_informal)

    回想 [nth_error] 函数的定义：

   Fixpoint nth_error {X : Type} (l : list X) (n : nat) : option X :=
     match l with
     | [] => None
     | a :: l' => if n =? O then Some a else nth_error l' (pred n)
     end.

   请仔细写出以下定理的非形式化证明：

   forall X l n, length l = n -> @nth_error X l n = None

   务必【明确地】陈述归纳假设。
*)
(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_informal_proof : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** 丘奇数（进阶） *)

(** 以下练习使用【邱奇数|Church Numerals】探讨了另一种定义自然数的方式，
    它以数学家 Alonzo Church 命名。
    我们可以将自然数 [n] 表示为一个函数，
    它接受一个函数 [f] 作为参数并返回迭代了 [n] 次的 [f]。 *)

Module Church.
Definition cnat := forall X : Type, (X -> X) -> X -> X.

(** 我们来看看如何用这种记法来写数。将函数迭代一次应当与将它应用一次相同。
    因此： *)

Definition one : cnat :=
  fun (X : Type) (f : X -> X) (x : X) => f x.

(** 与此类似，[two] 应当对其参数应用两次 [f]： *)

Definition two : cnat :=
  fun (X : Type) (f : X -> X) (x : X) => f (f x).

(** 定义 [zero] 有点刁钻：我们如何「将函数应用零次」？答案很简单：
    把参数原样返回就好。 *)

Definition zero : cnat :=
  fun (X : Type) (f : X -> X) (x : X) => x.

(** 更一般地说，数 [n] 可以写作 [fun X f x => f (f ... (f x) ...)]，
    其中 [f] 出现了 [n] 次。我们非形式化地将其记作 [fun X f x => f^n x]，
    并约定 [f^0 x] 为 [x]。要特别注意我们之前定义 [doit3times]
    函数的方式就是 [3] 的邱奇数表示。 *)

Definition three : cnat := @doit3times.

(** 因此，[n X f x] 表示「做 [n] 次」，其中 [n] 是一个
    「【邱奇数|Church Numeral】」，而「它」表示从 [x] 开始应用 [f]。

    另一种理解「【邱奇表示|Church Representation】」的方式是：
    函数 [f] 表示 [X] 上的「【后继|Successor】」操作，而值 [x]
    表示 [X] 的零元素。我们甚至可以用这些名称改写，使其更清楚： *)

Definition zero' : cnat :=
  fun (X : Type) (succ : X -> X) (zero : X) => zero.
Definition one' : cnat :=
  fun (X : Type) (succ : X -> X) (zero : X) => succ zero.
Definition two' : cnat :=
  fun (X : Type) (succ : X -> X) (zero : X) => succ (succ zero).

(** 如果我们传入 [S] 作为 [succ]，并传入 [O] 作为 [zero]，
    甚至会得到「【皮亚诺自然数|Peano Naturals】」作为结果： *)

Example zero_church_peano : zero nat S O = 0.
Proof. reflexivity. Qed.

Example one_church_peano : one nat S O = 1.
Proof. reflexivity. Qed.

Example two_church_peano : two nat S O = 2.
Proof. reflexivity. Qed.

(** 邱奇数一个非常有趣的含意是：严格来说，
    我们并不需要将自然数内建到函数式编程语言中，
    甚至也不需要能用归纳数据类型来定义它们。
    可以纯粹用函数来表示它们（尽管效率不高）。

    当然，仅仅「表示」数字是不够的；我们还需要能够用这种表示进行算术运算。
    请补全以下函数的定义来展示我们可以做到这一点。请使用 [reflexivity]
    证明对应的单元测试，以确保它们通过。 *)

(** **** Exercise: 2 stars, advanced (church_scc) *)

(** 定义一个函数，用于计算邱奇数的后继。给定邱奇数 [n]，
    它的后继 [scc n] 应当比 [n] 多迭代一次其函数参数。也就是说，
    给定 [fun X f x => f^n x] 作为输入，[scc] 应当产生
    [fun X f x => f^(n+1) x] 作为输出。换言之，先做 [n] 次，然后再做一次。 *)

Definition scc (n : cnat) : cnat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example scc_1 : scc zero = one.
Proof. (* FILL IN HERE *) Admitted.

Example scc_2 : scc one = two.
Proof. (* FILL IN HERE *) Admitted.

Example scc_3 : scc two = three.
Proof. (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, advanced (church_plus) *)

(** 定义一个函数，用于计算两个邱奇数的加法。给定
    [fun X f x => f^n x] 和 [fun X f x => f^m x] 作为输入，
    [plus] 应当产生 [fun X f x => f^(n + m) x] 作为输出。
    换言之，先做 [n] 次，然后再多做 [m] 次。

    提示：邱奇数的「zero」参数不必只是 [x]。 *)

Definition plus (n m : cnat) : cnat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example plus_1 : plus zero one = one.
Proof. (* FILL IN HERE *) Admitted.

Example plus_2 : plus two three = plus three two.
Proof. (* FILL IN HERE *) Admitted.

Example plus_3 :
  plus (plus two two) three = plus one (plus three three).
Proof. (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, advanced (church_mult) *)

(** 定义一个函数，用于计算两个邱奇数的乘法。

    提示：邱奇数的「successor」参数不必只是 [f]。

    警告：Rocq 不会允许你将 [cnat] 本身作为邱奇数的类型 [X] 参数传入；
    你会得到一个「【宇宙不一致|Universe Inconsistency】」错误。这是 Rocq
    防止某个类型包含自身这种「【悖论|Paradox】」的方式。因此，请保持类型参数不变。 *)

Definition mult (n m : cnat) : cnat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example mult_1 : mult one one = one.
Proof. (* FILL IN HERE *) Admitted.

Example mult_2 : mult zero (plus three three) = zero.
Proof. (* FILL IN HERE *) Admitted.

Example mult_3 : mult two three = plus three three.
Proof. (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 3 stars, advanced (church_exp) *)

(** 幂运算： *)

(** 定义一个函数，用于计算两个邱奇数的「【幂运算|Exponentiation】」。

    提示：邱奇数的类型参数不必只是 [X]。但同样地，你不能将 [cnat]
    本身作为类型参数传入。找到正确的类型可能有些棘手。 *)

Definition exp (n m : cnat) : cnat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example exp_1 : exp two two = plus two two.
Proof. (* FILL IN HERE *) Admitted.

Example exp_2 : exp three zero = one.
Proof. (* FILL IN HERE *) Admitted.

Example exp_3 : exp three two = plus (mult two (mult two two)) one.
Proof. (* FILL IN HERE *) Admitted.

(** [] *)

End Church.
End Exercises.

(* 2026-11-26 07:18 *)
