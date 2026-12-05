(** * Poly: 多态与高阶函数 *)

(* 最后提醒：请勿将习题解答放在可以公开访问的地方，谢谢！ *)

(* Suppress some annoying warnings from Rocq: *)
Set Warnings "-notation-overridden".
From LF Require Export Lists.

(* ################################################################# *)
(** * 多态 *)

(** 本章继续发展函数式编程的基本概念。
    其中最关键的新思想是【多态|Polymorphism】（对函数所处理数据的类型进行抽象）
    和【高阶函数|Higher-Order Function】（把函数当作数据）。
    我们先从多态谈起。 *)

(* ================================================================= *)
(** ** 多态列表 *)

(** 上一章中，我们打交道的列表只包含数字。
    但有趣的程序显然还需要处理元素类型各异的列表，
    比如布尔值列表、列表的列表等。
    我们【可以】为其中的每一种都单独定义一个新的归纳数据类型，例如…… *)

Inductive boollist : Type :=
  | bool_nil
  | bool_cons (b : bool) (l : boollist).

(** ……不过这样很快就会变得乏味：我们不仅得为每种数据类型
    分别起不同的构造子名，更糟的是，还要为每个新定义重新实现
    所有列表处理函数（[length]、[app]、[rev] 等）以及它们的全部性质
    （[rev_length]、[app_assoc] 等）。 *)

(** 为避免这些重复，Rocq 支持定义【多态】归纳类型。
    例如，下面就是【多态列表|Polymorphic List】数据类型。 *)

Inductive list (X:Type) : Type :=
  | nil
  | cons (x : X) (l : list X).

(** 这与上一章中 [natlist] 的定义几乎完全相同，区别只在于：
    [cons] 构造子的 [nat] 参数换成了任意类型 [X]，
    首行的函数头中添加了 [X] 的绑定，
    而构造子类型中出现的 [natlist] 均换成了 [list X]。
    现在我们可以写 [list nat] 来代替 [natlist] 了。

    [list] 本身究竟是什么呢？一种不错的理解方式是：把 [list] 的定义
    看作从 [Type] 到 [Inductive] 定义的【函数】；或者更简洁地说，
    [list] 是从 [Type] 到 [Type] 的函数。对任何特定的类型 [X]，
    [list X] 就是由 [Inductive] 定义的、元素类型为 [X] 的列表集合。 *)


Check list : Type -> Type.

(** 定义 [list] 时给出的 [X] 会自动成为构造子 [nil] 和 [cons] 的参数。
    也就是说，[nil] 和 [cons] 现在是多态构造子；使用它们时，
    必须把所构造列表的类型作为第一个参数传入。
    例如，[nil nat] 就是类型为 [nat] 的空列表。 *)

Check (nil nat) : list nat.

(** 同样，[cons nat] 把一个类型为 [nat] 的元素添加到类型为
    [list nat] 的列表中。下面这个例子构造了一个只包含自然数 3 的列表： *)

Check (cons nat 3 (nil nat)) : list nat.

(** [nil] 的类型可能是什么呢？从定义中我们可以读出类型 [list X]，
    但这样会漏掉 [X] 作为 [list] 形参的绑定。[Type -> list X]
    并不能说明 [X] 的含义，[(X : Type) -> list X] 则更接近一些。
    Rocq 对此的记法是 [forall X : Type, list X]： *)

Check nil : forall X : Type, list X.

(** 类似地，[cons] 在定义中的类型看起来像 [X -> list X -> list X]；
    但若用上述约定来解释 [X] 的含义，得到的类型就是
    [forall X, X -> list X -> list X]。 *)

Check cons : forall X : Type, X -> list X -> list X.

(** （关于记法的附注：在 .v 文件中，量词「forall」是逐个字母拼写出来的。
    而在对应的 HTML 文件里（以及某些 IDE 显示 .v 文件时，具体取决于
    其显示设置），[forall] 通常排版成标准的数学符号「倒 A」，
    不过少数地方仍会看到拼写出来的「forall」。这只是排版习惯，
    含义并无任何差别。） *)

(** 每使用一次列表构造子都要提供一个类型参数，未免太累赘；
    我们很快就会看到减轻这种标注负担的办法。 *)

Check (cons nat 2 (cons nat 1 (nil nat)))
      : list nat.

(** 现在我们可以回过头来定义之前写下的列表处理函数的多态版本了。
    例如 [repeat]： *)

Fixpoint repeat (X : Type) (x : X) (count : nat) : list X :=
  match count with
  | 0 => nil X
  | S count' => cons X x (repeat X x count')
  end.

(** 与 [nil] 和 [cons] 一样，使用 [repeat] 时先给它一个类型，
    再给一个该类型的元素（以及一个数字）： *)

Example test_repeat1 :
  repeat nat 4 2 = cons nat 4 (cons nat 4 (nil nat)).
Proof. reflexivity. Qed.

(** 要用 [repeat] 构造其他种类的列表，
    只需用合适的类型参数将它实例化即可： *)

Example test_repeat2 :
  repeat bool false 1 = cons bool false (nil bool).
Proof. reflexivity. Qed.

(** **** 练习： 2 stars，标准，可选 (mumble_grumble)

    考虑以下两个归纳定义的类型： *)

Module MumbleGrumble.

Inductive mumble : Type :=
  | a
  | b (x : mumble) (y : nat)
  | c.

Inductive grumble (X:Type) : Type :=
  | d (m : mumble)
  | e (x : X).

(** 对于某个类型 [X]，下列各项中哪些是 [grumble X] 的良型元素？
    （在每行后填 YES 或 NO。）
      - [d (b a 5)]
      - [d mumble (b a 5)]
      - [d bool (b a 5)]
      - [e bool true]
      - [e mumble (b c 0)]
      - [e bool (b c 0)]
      - [c]  *)
(* 在这里填写 *)
End MumbleGrumble.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 类型标注的推断 *)

(** 我们再写一遍 [repeat] 的定义，不过这次不指定任何参数的类型。
    Rocq 还会接受它吗？ *)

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

(** 它与 [repeat] 的类型完全一致。Rocq 能够利用【类型推断|Type Inference】
    根据 [X]、[x] 和 [count] 的使用方式，推断出它们各自的类型。
    例如，[X] 被用作 [cons] 的参数，而 [cons] 期望第一个参数是 [Type]，
    因此 [X] 必定是 [Type]；用 [0] 和 [S] 来匹配 [count]，
    则说明 [count] 必定是 [nat]；如此等等。

    有了这种强大的功能，我们就不必处处写出显式的类型标注了；
    不过显式类型标注作为文档和健全性检查仍然相当有用，
    因此多数时候我们还是会继续使用它们。 *)

(* ----------------------------------------------------------------- *)
(** *** 类型参数的推断 *)

(** 要使用多态函数，除了其他参数之外，我们还必须给它传入一个或更多类型。
    例如，前面 [repeat] 函数体中的递归调用就必须传递类型 [X]。
    但 [repeat] 的第二个参数是 [X] 的元素，第一个参数显然只能是 [X]，
    那又何必显式地写出来呢？

    幸运的是，Rocq 允许我们避免这种冗余。
    在任何类型参数的位置上，我们都可以写一个「洞」[_]，
    意思就是「请自行推断这里该填什么」。
    更确切地说，当 Rocq 遇到 [_] 时，它会尝试【归一|Unification】所有局部可用的信息，
    包括被应用函数的类型、其他参数的类型，以及应用出现处语境所期望的类型，
    以此确定 [_] 应当替换成哪个具体类型。

    这听起来很像类型标注推断。实际上，这两个过程确实依赖同样的底层机制。
    除了像下面这样直接省略函数中某些参数的类型：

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

(** 在此例中，用 [_] 代替 [X] 并不能省多少事。
    但在很多情况下，无论击键次数还是可读性，差别都相当可观。
    例如，假设我们要写下一个包含数字 [1]、[2] 和 [3] 的列表。
    与其写成这样： *)

Definition list123 :=
  cons nat 1 (cons nat 2 (cons nat 3 (nil nat))).

(** ……我们可以改用洞写成这样： *)

Definition list123' :=
  cons _ 1 (cons _ 2 (cons _ 3 (nil _))).

(* ----------------------------------------------------------------- *)
(** *** 隐式参数 *)

(** 事实上还可以更进一步：只要告诉 Rocq 【总是】推断给定函数的类型参数，
    大多数情况下就连 [_] 也不用写了。

    [Arguments] 指令先指定函数（或构造子）的名字，
    再列出要当作隐式参数的（前导）参数名，每个名字都用花括号括起来。 *)

Arguments nil {X}.
Arguments cons {X}.
Arguments repeat {X}.

(** 现在这个例子中，我们完全不必提供任何类型参数了： *)

Definition list123'' := cons 1 (cons 2 (cons 3 nil)).

(** 另外，我们也可以在定义函数时直接声明某个参数为隐式参数，
    只需把它两边的圆括号换成花括号。例如： *)

Fixpoint repeat''' {X : Type} (x : X) (count : nat) : list X :=
  match count with
  | 0        => nil
  | S count' => cons x (repeat''' x count')
  end.

(** （注意，我们甚至不必在 [repeat'''] 的递归调用中提供类型参数。
    实际上，提供类型参数反而是错误的，因为 Rocq 并不期待它。） *)

(** 我们将尽可能采用后一种风格，但对于 [Inductive] 的构造子，
    仍会继续使用显式的 [Argument] 声明。原因在于：把归纳类型的形参
    标为隐式，会使该形参对类型本身也成为隐式的，而不只是对其构造子隐式。
    例如，考虑下面 [list] 类型的另一种定义： *)

Inductive list' {X:Type} : Type :=
  | nil'
  | cons' (x : X) (l : list').

(** 由于 [X] 被声明为对【整个】归纳定义（包括 [list'] 本身）都是隐式的，
    现在无论谈论的是数字列表、布尔值列表还是别的什么列表，
    我们都只能写 [list']，而不能写 [list' nat]、[list' bool] 之类；
    这就太过了。 *)

(** 作为本节的收尾，我们基于新的多态列表重新实现另外几个标准列表函数…… *)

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

(** 把参数声明为隐式有个小问题：Rocq 偶尔没有足够的局部信息
    来确定某个类型参数；这时，我们就需要告诉 Rocq，
    这一次想显式地给出该参数。例如，假设我们写下： *)

Fail Definition mynil := nil.

(** （[Definition] 前面的 [Fail] 限定符可用于【任何】指令，
    它的作用是确保该指令在执行时确实会失败。若指令确实失败，
    Rocq 会打印出相应的错误信息，但之后仍会继续处理文件余下的部分。）

    在这里，Rocq 之所以报错，是因为它不知道该给 [nil] 提供哪个类型参数。
    我们可以提供一个显式的类型声明来帮它，这样 Rocq 在「应用」[nil]
    时就有更多信息可用了： *)

Definition mynil : list nat := nil.

(** 另外，我们还可以通过在函数名前加 [@] 来禁用 [nil] 的隐式参数。
    这样就能把 [@nil] 【显式】应用到合适的类型上。 *)

Check @nil : forall X : Type, list X.

Definition mynil' := @nil nat.

(** （注意，这里不能省略 [@] 而只写 [nil nat]：上面的
    【隐式参数|Implicit Arguments】声明意味着，Rocq 现在会把 [nil nat]
    解释为 [@nil ?X nat]，其中 [?X] 是某个未知类型，
    应由【隐式参数合成|Implicit Argument Synthesis】来填充。） *)
Fail Check (nil nat).

(** 利用参数推断和隐式参数，我们可以像前面那样为列表定义方便的记法。
    由于已经让构造子的类型参数成为隐式的，Rocq 在使用这些记法时
    会自动推断它们。 *)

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

(** **** 练习： 2 stars，标准 (poly_exercises)

    下面是几个简单的练习，与 [Lists] 一章中的练习类似，用于练习多态。
    请完成下面的证明。 *)

Theorem app_nil_r : forall (X : Type), forall l : list X,
  l ++ [] = l.
Proof.
  (* 在这里填写 *) Admitted.

Theorem app_assoc : forall A (l m n : list A),
  l ++ m ++ n = (l ++ m) ++ n.
Proof.
  (* 在这里填写 *) Admitted.

Lemma app_length : forall (X : Type) (l1 l2 : list X),
  length (l1 ++ l2) = length l1 + length l2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (more_poly_exercises)

    下面这些练习稍微更有趣一些…… *)

Theorem rev_app_distr: forall X (l1 l2 : list X),
  rev (l1 ++ l2) = rev l2 ++ rev l1.
Proof.
  (* 在这里填写 *) Admitted.

Theorem rev_involutive : forall X : Type, forall l : list X,
  rev (rev l) = l.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 多态序对 *)

(** 按照同样的模式，上一章给出的数值序对定义可以推广为
    【多态序对|Polymorphic Pairs】，它通常称为【积|Products】： *)

Inductive prod (X Y : Type) : Type :=
| pair (x : X) (y : Y).

Arguments pair {X} {Y}.

(** 与列表一样，我们把类型参数设为隐式，
    并定义大家熟悉的具体记法。 *)

Notation "( x , y )" := (pair x y).

(** 我们也可以用 [Notation] 机制来定义标准的【积类型|Product Types】
    （即序对的类型）记法： *)

Notation "X * Y" := (prod X Y) : type_scope.

(** （标注 [: type_scope] 告诉 Rocq，这个缩写只能在解析类型时使用，
    而不能在解析表达式时使用，从而避免与乘号冲突。） *)

(** 初学时很容易把 [(x,y)] 和 [X*Y] 搞混。请记住，[(x,y)]
    是由另外两个值构造出的【值】，而 [X*Y] 是由另外两个类型构造出的【类型】。
    若 [x] 的类型为 [X]、[y] 的类型为 [Y]，则 [(x,y)] 的类型为 [X*Y]。 *)

(** 第一和第二【投影函数|Projection Function】现在看起来
    和任何函数式编程语言中的都差不多了： *)

Definition fst {X Y : Type} (p : X * Y) : X :=
  match p with
  | (x, y) => x
  end.

Definition snd {X Y : Type} (p : X * Y) : Y :=
  match p with
  | (x, y) => y
  end.

(** 下面这个函数接受两个列表，把它们合并成一个序对列表。
    在其他函数式语言中，它通常称为 [zip]；为了与 Rocq 标准库保持一致，
    我们称它为 [combine]。 *)

Fixpoint combine {X Y : Type} (lx : list X) (ly : list Y)
           : list (X*Y) :=
  match lx, ly with
  | [], _ => []
  | _, [] => []
  | x :: tx, y :: ty => (x, y) :: (combine tx ty)
  end.

(** **** 练习： 1 star，标准，可选 (combine_checks)

    请试着在纸上回答下列问题，并在 Rocq 中检验你的答案：
    - [combine] 的类型是什么？（即 [Check @combine] 会打印出什么？）
    - 以下指令会打印出什么？

        Compute (combine [1;2] [false;false;true;true]).
*)
(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (split)

    函数 [split] 是 [combine] 的【右逆|Right Inverse】：
    它接受一个序对列表，返回一个由两个列表组成的序对。
    在很多函数式语言中，它称为 [unzip]。

    请在下面补全 [split] 的定义，并确保它能通过给定的单元测试。 *)

Fixpoint split {X Y : Type} (l : list (X*Y)) : (list X) * (list Y)
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_split:
  split [(1,false);(2,false)] = ([1;2],[false;false]).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 多态选项 *)

(** 目前要介绍的最后一种多态类型是【多态选项|Polymorphic Options】，
    它推广了上一章中的 [natoption]。
    （标准库已经定义了 [option]，而且下面要用的正是标准库中的那个，
    所以我们把定义放在一个模块里。） *)

Module OptionPlayground.

Inductive option (X:Type) : Type :=
  | Some (x : X)
  | None.

Arguments Some {X}.
Arguments None {X}.

End OptionPlayground.

(** 现在我们可以重写 [nth_error]，使它适用于任意元素类型的列表。 *)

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

(** **** 练习： 1 star，标准，可选 (hd_error_poly)

    请完成上一章 [hd_error] 函数的多态版本，确保它能通过下面的单元测试。 *)

Definition hd_error {X : Type} (l : list X) : option X
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 再说一次，若要强制把隐式参数变成显式参数，可以在函数名前使用 [@]。 *)

Check @hd_error : forall X : Type, list X -> option X.

Example test_hd_error1 : hd_error [1;2] = Some 1.
 (* 在这里填写 *) Admitted.
Example test_hd_error2 : hd_error  [[1];[2]]  = Some [1].
 (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 函数作为数据 *)

(** 与大多数现代编程语言一样（尤其是 OCaml、Haskell、Racket、
    Scala、Clojure 等其他「函数式」语言），Rocq 也把函数当作
    【一等公民|First-Class Citizens】，允许把函数作为参数传给其他函数、
    作为结果返回、存入数据结构，等等。 *)

(* ================================================================= *)
(** ** 高阶函数 *)

(** 操作其他函数的函数通常称为【高阶函数】。下面是一个简单的例子： *)

Definition doit3times {X : Type} (f : X -> X) (n : X) : X :=
  f (f (f n)).

(** 这里的参数 [f] 本身就是一个从 [X] 到 [X] 的函数；
    [doit3times] 的函数体把 [f] 对某个值 [n] 应用三次。 *)

Check @doit3times : forall X : Type, (X -> X) -> X -> X.

Example test_doit3times: doit3times minustwo 9 = 3.
Proof. reflexivity. Qed.

Example test_doit3times': doit3times negb true = false.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** 过滤器 *)

(** 下面是一个更有用的高阶函数：它接受一个由 [X] 组成的列表和
    一个 [X] 上的【谓词|Predicate】（即从 [X] 到 [bool] 的函数），
    并「过滤」该列表，得到一个只包含那些使谓词返回 [true] 的元素的新列表。 *)

Fixpoint filter {X : Type} (test : X->bool) (l : list X) : list X :=
  match l with
  | [] => []
  | h :: t =>
    if test h then h :: (filter test t)
    else filter test t
  end.

(** 例如，若把 [filter] 应用于谓词 [even] 和一个数字列表 [l]，
    它就会返回一个只包含 [l] 中偶数的列表。 *)

Example test_filter1: filter even [1;2;3;4] = [2;4].
Proof. reflexivity. Qed.

Definition length_is_1 {X : Type} (l : list X) : bool :=
  (length l) =? 1.

Example test_filter2:
    filter length_is_1
           [ [1; 2]; [3]; [4]; [5;6;7]; []; [8] ]
  = [ [3]; [4]; [8] ].
Proof. reflexivity. Qed.

(** 我们可以借助 [filter]，给出 [Lists] 一章中
    [countoddmembers] 函数的简洁版本。 *)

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

(** 在上面那个例子中，仅仅为了把 [length_is_1] 作为参数传给 [filter]，
    就不得不定义这个函数并给它取个名字，而我们多半再也不会用到它，
    这多少有点令人遗憾。确实，使用高阶函数时，我们【经常】想传入
    一些「一次性」、以后再也不会用的函数；若还得给每个这样的函数取名，
    就太繁琐了。

    幸运的是，有更好的办法：我们可以在需要时直接构造一个函数，
    而不必在顶层声明它，也不必给它取名。 *)

Example test_anon_fun':
  doit3times (fun n => n * n) 2 = 256.
Proof. reflexivity. Qed.

(** 表达式 [(fun n => n * n)] 可以读作「给定一个数 [n]，就返回 [n * n] 的函数」。 *)

(** 下面用匿名函数重写前面的 [filter] 示例： *)

Example test_filter2':
    filter (fun l => (length l) =? 1)
           [ [1; 2]; [3]; [4]; [5;6;7]; []; [8] ]
  = [ [3]; [4]; [8] ].
Proof. reflexivity. Qed.

(** **** 练习： 2 stars，标准 (filter_even_gt7)

    使用 [filter]（而非 [Fixpoint]）编写 Rocq 函数 [filter_even_gt7]，
    它接受一个自然数列表作为输入，返回一个仅由其中偶数且大于 7 的元素
    组成的列表。 *)

Definition filter_even_gt7 (l : list nat) : list nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_filter_even_gt7_1 :
  filter_even_gt7 [1;2;6;9;10;3;12;8] = [10;12;8].
 (* 在这里填写 *) Admitted.

Example test_filter_even_gt7_2 :
  filter_even_gt7 [5;2;6;19;129] = [].
 (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (partition)

    请使用 [filter] 编写 Rocq 函数 [partition]：给定一个类型 [X]、
    一个类型为 [X -> bool] 的谓词和一个 [list X]，它应返回一个
    由两个列表组成的序对。序对的第一个成员是原列表中满足该测试的元素
    组成的子列表，第二个成员则是不满足该测试的元素组成的子列表。
    两个子列表中元素的顺序应与它们在原列表中的顺序相同。 *)

Definition partition {X : Type}
                     (test : X -> bool)
                     (l : list X)
                   : list X * list X
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_partition1: partition odd [1;2;3;4;5] = ([1;3;5], [2;4]).
(* 在这里填写 *) Admitted.
Example test_partition2: partition (fun x => false) [5;9;0] = ([], [5;9;0]).
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 映射 *)

(** 另一个方便的高阶函数是 [map]。 *)

Fixpoint map {X Y : Type} (f : X->Y) (l : list X) : list Y :=
  match l with
  | []     => []
  | h :: t => (f h) :: (map f t)
  end.

(** 它接受一个函数 [f] 和一个列表 [ l = [n1, n2, n3, ...] ]，
    返回列表 [ [f n1, f n2, f n3,...] ]，其中 [f] 依次应用于 [l]
    的每个元素。例如： *)

Example test_map1: map (fun x => plus 3 x) [2;0;2] = [5;3;5].
Proof. reflexivity. Qed.

(** 输入列表和输出列表的元素类型不必相同。因为 [map] 接受
    【两个】类型参数 [X] 和 [Y]，所以它可以把一个数字列表和一个
    从数字到布尔值的函数作为参数，得到一个布尔值列表： *)

Example test_map2:
  map odd [2;1;2;5] = [false;true;false;true].
Proof. reflexivity. Qed.

(** 它甚至可以作用于一个数字列表和一个从数字到布尔值
    【列表】的函数，得到一个布尔值的【列表的列表】： *)

Example test_map3:
    map (fun n => [even n;odd n]) [2;1;2;5]
  = [[true;false];[false;true];[true;false];[false;true]].
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** *** 练习 *)

(** **** 练习： 3 stars，标准 (map_rev)

    请证明 [map] 与 [rev] 可交换。（提示：你可能需要定义一个辅助引理。） *)

Theorem map_rev : forall (X Y : Type) (f : X -> Y) (l : list X),
  map f (rev l) = rev (map f l).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (flat_map)

    函数 [map] 用一个类型为 [X -> Y] 的函数把 [list X] 映射为 [list Y]。
    我们可以定义类似的函数 [flat_map]，它用一个类型为 [X -> list Y]
    的函数 [f] 把 [list X] 映射为 [list Y]。你的定义应当通过「压平」[f]
    的结果来工作，就像这样：

        flat_map (fun n => [n;n+1;n+2]) [1;5;10]
      = [1; 2; 3; 5; 6; 7; 10; 11; 12].
*)

Fixpoint flat_map {X Y: Type} (f: X -> list Y) (l: list X)
                   : list Y
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_flat_map1:
  flat_map (fun n => [n;n;n]) [1;5;4]
  = [1; 1; 1; 5; 5; 5; 4; 4; 4].
 (* 在这里填写 *) Admitted.
(** [] *)

(** 列表并非唯一能让 [map] 有意义的归纳类型。下面是针对 [option] 类型的一个 [map]： *)

Definition option_map {X Y : Type} (f : X -> Y) (xo : option X)
                      : option Y :=
  match xo with
  | None => None
  | Some x => Some (f x)
  end.

(** **** 练习： 2 stars，标准，可选 (implicit_args)

    [filter] 和 [map] 的定义与使用在很多地方用了隐式参数。
    请把隐式参数外面的花括号换成圆括号，再在必要处补上显式的类型参数，
    并用 Rocq 检查你是否改对了。
    （本练习不用提交；做它时最好复制一份本文件，用完就可以丢掉。）
*)
(** [] *)

(* ================================================================= *)
(** ** 折叠 *)

(** 还有一个更强大的高阶函数，叫做 [fold]。Google 的 map/reduce
    分布式编程框架，其核心的 [reduce] 操作正是受这个函数启发而来。 *)

Fixpoint fold {X Y: Type} (f : X -> Y -> Y) (l : list X) (b : Y)
                         : Y :=
  match l with
  | nil => b
  | h :: t => f h (fold f t b)
  end.

(** 直观地说，[fold] 的作用就是把给定的二元运算符 [f]
    插入给定列表的每对相邻元素之间。例如，[ fold plus [1;2;3;4] ]
    直观上表示 [1+2+3+4]。为了精确起见，还需要一个「起始元素」，
    作为 [f] 最初的第二个输入。因此，例如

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

(** **** 练习： 1 star，标准，可选 (fold_types_different)

    注意，[fold] 的类型由 [X] 和 [Y] 这【两个】类型变量参数化，
    而参数 [f] 是一个接受 [X] 和 [Y] 并返回 [Y] 的二元运算符。
    上面的 [foldexample4] 就是一个 [X] 与 [Y] 不同且有用的例子。
    你还能想到其他例子吗？ *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 返回函数的函数 *)

(** 目前讨论过的大部分高阶函数都以函数为参数。
    下面来看几个以【返回】函数为结果的例子。首先是一个接受值 [x]
    （取自某个类型 [X]）的函数，它返回一个从 [nat] 到 [X] 的函数；
    后者无论何时被调用，都会忽略自己的 [nat] 参数而返回 [x]。 *)

Definition constfun {X : Type} (x : X) : nat -> X :=
  fun (k:nat) => x.

Definition ftrue := constfun true.

Example constfun_example1 : ftrue 0 = true.
Proof. reflexivity. Qed.

Example constfun_example2 : (constfun 5) 99 = 5.
Proof. reflexivity. Qed.

(** 事实上，前面见过的多参数函数同样是「把函数作为数据传递」的例子。
    要理解这一点，请回想 [plus] 的类型。 *)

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
    在 Rocq 中，类型构造子 [->] 是【右结合|Right-Associative】的，
    因此像 [A -> B -> C] 这样的函数类型会被解析为 [A -> (B -> C)]，
    即「从 A 到（从 B 到 C 的函数）的函数」。

    我们可以不把 [fold] 看成一个三参数函数，而是把它看成一个单参数函数，它会：

    1. 接受一个类型为 [X -> Y -> Y] 的参数 [f]
    2. 返回一个类型为 [list X -> Y -> Y]、且「记住」[f] 的函数

    当我们写 [fold plus] 时，我们把 [fold] 的第一个参数 [plus] 交给它，
    得到的是一个特化的函数，它可以对任意数字列表的元素求和。
    这个新函数仍然期待另外两个参数：一个列表和一个起始值。 *)

(* ################################################################# *)
(** * 附加练习 *)

Module Exercises.

(** **** 练习： 2 stars，标准 (fold_length)

    列表上许多常见的函数都可以用 [fold] 实现。例如，下面是
    [length] 的另一种定义： *)

Definition fold_length {X : Type} (l : list X) : nat :=
  fold (fun _ n => S n) l 0.

Example test_fold_length1 : fold_length [4;7;0] = 3.
Proof. reflexivity. Qed.

(** 请证明 [fold_length] 的正确性。

    提示：你可能会遇到这种情况：[simpl] 看上去应当能化简 [fold_length]，
    却什么也不做。这时可以用 [unfold] 策略在化简之前内联函数定义，
    例如 [unfold fold_length. simpl.]。下一章会进一步讨论这个策略。 *)

Theorem fold_length_correct : forall X (l : list X),
  fold_length l = length l.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (fold_map)

    我们也可以用 [fold] 来定义 [map]。请补全下面的 [fold_map]。 *)

Definition fold_map {X Y: Type} (f: X -> Y) (l: list X) : list Y
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 写出定理 [fold_map_correct]，说明 [fold_map] 是正确的，并在 Rocq 中证明它。
    （提示：同样要记住，先 [unfold] 再 [simpl] 可能会有帮助。） *)

(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_fold_map : option (nat*string) := None.
(** [] *)

(** **** 练习： 2 stars，高级 (currying)

    类型 [X -> Y -> Z] 可以理解为描述这样的函数：它接受两个参数，
    一个类型为 [X]，另一个类型为 [Y]，并返回类型为 [Z] 的结果。
    回想关于部分应用的讨论：这个类型加上完整括号后写作 [X -> (Y -> Z)]。
    也就是说，若有 [f : X -> Y -> Z]，并给 [f] 一个类型为 [X] 的输入，
    它就会输出一个类型为 [Y -> Z] 的函数；再给这个函数一个类型为 [Y] 的输入，
    它就会返回类型为 [Z] 的结果。换言之，Rocq 中的每个函数都只接受一个输入，
    只是有些函数会返回一个函数作为输出。这正是部分应用得以成立的原因，
    正如上面 [plus3] 的例子所示。

    相比之下，类型为 [X * Y -> Z] 的函数（加上完整括号后写作 [(X * Y) -> Z]）
    要求其唯一的输入是一个序对。两个参数必须一次性给出，不存在部分应用的可能。

    可以在两种类型之间转换函数。从 [X * Y -> Z] 到 [X -> Y -> Z] 的转换
    称为【柯里化|Currying】，以纪念逻辑学家 Haskell Curry。
    从 [X -> Y -> Z] 到 [X * Y -> Z] 的转换称为【反柯里化|Uncurrying】。  *)

(** 我们可以如下定义柯里化： *)

Definition prod_curry {X Y Z : Type}
  (f : X * Y -> Z) (x : X) (y : Y) : Z := f (x, y).

(** 作为练习，请定义它的逆 [prod_uncurry]，
    然后证明下面的定理，以说明二者确实互为逆。 *)

Definition prod_uncurry {X Y Z : Type}
  (f : X -> Y -> Z) (p : X * Y) : Z
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 作为柯里化用途的一个（平凡）例子，我们可以用它来缩短上面见过的一个例子： *)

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
  (* 在这里填写 *) Admitted.

Theorem curry_uncurry : forall (X Y Z : Type)
                        (f : (X * Y) -> Z) (p : X * Y),
  prod_uncurry (prod_curry f) p = f p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，高级，可选 (nth_error_informal)

    回想一下 [nth_error] 函数的定义：

   Fixpoint nth_error {X : Type} (l : list X) (n : nat) : option X :=
     match l with
     | [] => None
     | a :: l' => if n =? O then Some a else nth_error l' (pred n)
     end.

   请仔细写出以下定理的非形式化证明：

   forall X l n, length l = n -> @nth_error X l n = None

   务必【明确地】陈述归纳假设。
*)
(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_informal_proof : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** 邱奇数（进阶） *)

(** 以下练习借助【邱奇数|Church Numerals】探讨另一种定义自然数的方式。
    邱奇数以其发明者、数学家 Alonzo Church 命名。
    我们可以把自然数 [n] 表示为一个函数：
    它接受一个函数 [f] 作为参数，并返回 [f] 迭代 [n] 次的结果。 *)

Module Church.
Definition cnat := forall X : Type, (X -> X) -> X -> X.

(** 我们来看看如何用这种记法写出一些数。把函数迭代一次，应当与直接应用它一次相同。
    因此： *)

Definition one : cnat :=
  fun (X : Type) (f : X -> X) (x : X) => f x.

(** 与此类似，[two] 应当对其参数应用两次 [f]： *)

Definition two : cnat :=
  fun (X : Type) (f : X -> X) (x : X) => f (f x).

(** 定义 [zero] 要稍微棘手一些：怎样才能「把一个函数应用零次」？
    答案其实很简单：把参数原封不动地返回即可。 *)

Definition zero : cnat :=
  fun (X : Type) (f : X -> X) (x : X) => x.

(** 更一般地说，数 [n] 可以写作 [fun X f x => f (f ... (f x) ...)]，
    其中 [f] 出现了 [n] 次。我们把它非形式化地记作 [fun X f x => f^n x]，
    并约定 [f^0 x] 为 [x]。注意，我们前面定义的 [doit3times]
    函数其实就是 [3] 的邱奇表示。 *)

Definition three : cnat := @doit3times.

(** 所以，[n X f x] 表示「做 [n] 次」，其中 [n] 是邱奇数，
    「它」则指从 [x] 开始应用 [f]。

    另一种理解【邱奇表示|Church Representation】的方式是：
    函数 [f] 表示 [X] 上的【后继|Successor】操作，而值 [x]
    表示 [X] 的零元素。我们甚至可以用这些名字改写，让它更清楚： *)

Definition zero' : cnat :=
  fun (X : Type) (succ : X -> X) (zero : X) => zero.
Definition one' : cnat :=
  fun (X : Type) (succ : X -> X) (zero : X) => succ zero.
Definition two' : cnat :=
  fun (X : Type) (succ : X -> X) (zero : X) => succ (succ zero).

(** 若把 [S] 作为 [succ]、[O] 作为 [zero] 传入，
    甚至可以得到【皮亚诺自然数|Peano Naturals】： *)

Example zero_church_peano : zero nat S O = 0.
Proof. reflexivity. Qed.

Example one_church_peano : one nat S O = 1.
Proof. reflexivity. Qed.

Example two_church_peano : two nat S O = 2.
Proof. reflexivity. Qed.

(** 邱奇数的一个非常有趣的推论是：严格来说，函数式编程语言
    并不需要把自然数作为内建类型，甚至不需要能用归纳数据类型来定义自然数；
    完全可以（尽管效率不高）只用函数来表示它们。

    当然，仅仅「表示」数字还不够，我们还需要能对这种表示做算术运算。
    请补全下面这些函数的定义，以说明我们确实可以做到。
    请用 [reflexivity] 证明相应的单元测试，确保它们通过。 *)

(** **** 练习： 2 stars，高级 (church_scc) *)

(** 定义一个计算邱奇数后继的函数。给定邱奇数 [n]，
    其后继 [scc n] 对其函数参数的迭代次数应比 [n] 多一次。也就是说，
    若输入为 [fun X f x => f^n x]，则 [scc] 应输出
    [fun X f x => f^(n+1) x]。换言之，先做 [n] 次，再做一次。 *)

Definition scc (n : cnat) : cnat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example scc_1 : scc zero = one.
Proof. (* 在这里填写 *) Admitted.

Example scc_2 : scc one = two.
Proof. (* 在这里填写 *) Admitted.

Example scc_3 : scc two = three.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，高级 (church_plus) *)

(** 定义一个计算两个邱奇数之和的函数。若输入为
    [fun X f x => f^n x] 和 [fun X f x => f^m x]，
    则 [plus] 应输出 [fun X f x => f^(n + m) x]。
    换言之，先做 [n] 次，再做 [m] 次。

    提示：邱奇数的「zero」参数不必只是 [x]。 *)

Definition plus (n m : cnat) : cnat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example plus_1 : plus zero one = one.
Proof. (* 在这里填写 *) Admitted.

Example plus_2 : plus two three = plus three two.
Proof. (* 在这里填写 *) Admitted.

Example plus_3 :
  plus (plus two two) three = plus one (plus three three).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，高级 (church_mult) *)

(** 定义一个计算两个邱奇数之积的函数。

    提示：邱奇数的「successor」参数不必只是 [f]。

    警告：Rocq 不允许把 [cnat] 本身作为邱奇数的类型参数 [X] 传入；
    否则会得到【宇宙不一致|Universe Inconsistency】错误。
    这是 Rocq 防止出现「类型包含自身」这种【悖论|Paradox】的方式。
    因此，请让类型参数保持不变。 *)

Definition mult (n m : cnat) : cnat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example mult_1 : mult one one = one.
Proof. (* 在这里填写 *) Admitted.

Example mult_2 : mult zero (plus three three) = zero.
Proof. (* 在这里填写 *) Admitted.

Example mult_3 : mult two three = plus three three.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，高级 (church_exp) *)

(** 幂运算： *)

(** 定义一个对两个邱奇数做【幂运算|Exponentiation】的函数。

    提示：邱奇数的类型参数不必只是 [X]。但同样地，不能把 [cnat]
    本身作为类型参数传入。找到正确的类型可能有些棘手。 *)

Definition exp (n m : cnat) : cnat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example exp_1 : exp two two = plus two two.
Proof. (* 在这里填写 *) Admitted.

Example exp_2 : exp three zero = one.
Proof. (* 在这里填写 *) Admitted.

Example exp_3 : exp three two = plus (mult two (mult two two)) one.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

End Church.
End Exercises.

(* 2026-12-05 18:49 *)
