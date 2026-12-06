(** * Lists: 使用结构化的数据 *)

From LF Require Export Induction.
Module NatList.

(* ################################################################# *)
(** * 数值序对 *)

(** 在 [Inductive] 类型定义中，每个【构造子|Constructor】可以有任意多个参数。
    可以没有（如 [true] 和 [O]），可以只有一个（如 [S]），也可以超过一个
    （如 [nybble]，以及下文所示）： *)

Inductive natprod : Type :=
  | pair (n1 n2 : nat).

(** 此声明可以读作：「构造数值序对的唯一方式，是将构造子 [pair]
    应用到两个 [nat] 类型的参数上。」 *)

Check (pair 3 5) : natprod.

(** 以下函数通过模式匹配，提取序对中第一个和第二个分量。 *)

Definition fst (p : natprod) : nat :=
  match p with
  | pair x y => x
  end.

Definition snd (p : natprod) : nat :=
  match p with
  | pair x y => y
  end.

Compute (fst (pair 3 5)).
(* ===> 3 *)

(** 由于序对十分常用，不妨以标准的数学记法 [(x,y)] 取代 [pair x y]。
    通过 [Notation] 向 Rocq 声明该记法： *)

Notation "( x , y )" := (pair x y).

(** 新记法在表达式和模式匹配中均可使用。 *)

Compute (fst (3,5)).

Definition fst' (p : natprod) : nat :=
  match p with
  | (x,y) => x
  end.

Definition snd' (p : natprod) : nat :=
  match p with
  | (x,y) => y
  end.

Definition swap_pair (p : natprod) : natprod :=
  match p with
  | (x,y) => (y,x)
  end.

(** 注意，不要将序对【模式匹配|Pattern Matching】（带括号：[(x, y)]）
    与之前见过的【多重模式|Multiple Pattern】语法（不带括号：[x, y]）
    混淆。上面的示例展示了如何对元素为 [x] 和 [y] 的序对进行模式匹配；
    而 [Basics] 中 [minus] 的定义，则是对值 [n] 和 [m] 分别匹配：

       Fixpoint minus (n m : nat) : nat :=
         match n, m with
         | O   , _    => O
         | S _ , O    => n
         | S n', S m' => minus n' m'
         end.

    两者差别虽小，但值得厘清：它们并不相同。例如，以下定义是
    【非良构|Ill-Formed】的：

        (* 无法用多重模式匹配序对： *)
        Definition bad_fst (p : natprod) : nat :=
          match p with
          | x, y => x
          end.

        (* 无法用序对模式匹配多个值： *)
        Definition bad_minus (n m : nat) : nat :=
          match n, m with
          | (O   , _   ) => O
          | (S _ , O   ) => n
          | (S n', S m') => bad_minus n' m'
          end.
*)

(** 若以稍显古怪的方式陈述序对的性质，则有时只需
    [reflexivity] 及其内置化简即可完成证明： *)

Theorem surjective_pairing' : forall (n m : nat),
  (n,m) = (fst (n,m), snd (n,m)).
Proof.
  reflexivity. Qed.

(** 但若换一种更自然的方式来陈述这条引理，只用 [reflexivity]
    就不够了： *)

Theorem surjective_pairing_stuck : forall (p : natprod),
  p = (fst p, snd p).
Proof.
  simpl. (* 什么也没化简！ *)
Abort.

(** 我们还需要向 Rocq 展示 [p] 的具体结构，这样 [simpl] 才能执行
    [fst] 和 [snd] 中的模式匹配。[destruct] 即可做到这一点。 *)

Theorem surjective_pairing : forall (p : natprod),
  p = (fst p, snd p).
Proof.
  intros p. destruct p as [n m]. simpl. reflexivity. Qed.

(** 注意：不同于解构自然数产生两个子目标，[destruct] 在此只产生
    一个子目标。这是因为 [natprod] 只有一种构造方式。 *)

(** **** 练习： 1 star，标准 (snd_fst_is_swap) *)
Theorem snd_fst_is_swap : forall (p : natprod),
  (snd p, fst p) = swap_pair p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准，可选 (fst_swap_is_snd) *)
Theorem fst_swap_is_snd : forall (p : natprod),
  fst (swap_pair p) = snd p.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 数值列表 *)

(** 推广序对的定义，数值【列表】类型可以这样描述：
    「一个列表要么是空列表，要么是一个数与另一个列表组成的序对。」 *)

Inductive natlist : Type :=
  | nil
  | cons (n : nat) (l : natlist).

(** 例如，这是一个三元素列表： *)

Definition mylist := cons 1 (cons 2 (cons 3 nil)).

(** 和序对一样，用熟悉的编程记法来表示列表会更方便。
    下面的声明让我们可以把 [::] 用作 [cons] 的中缀运算符，
    并把方括号用作构造列表的【外缀|Outfix】记法。 *)

Notation "x :: l" := (cons x l)
                     (at level 60, right associativity).
Notation "[ ]" := nil.
Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).

(** 不必完全理解这些声明的细节；若感兴趣，下面简要说明其原理。
    注解「[right associativity]」告诉 Rocq 在遇到多个 [::]
    时如何给表达式加括号，如此一来，下面三个声明的含义完全相同： *)

Definition mylist1 := 1 :: (2 :: (3 :: nil)).
Definition mylist2 := 1 :: 2 :: 3 :: nil.
Definition mylist3 := [1;2;3].

(** 「[at level 60]」告诉 Rocq 当表达式同时包含 [::] 与其他中缀运算符时
    该如何加括号。例如，我们已将 [+] 定义为 [plus] 的中缀记法，优先级为 50：

  Notation "x + y" := (plus x y) (at level 50, left associativity).

    [+] 比 [::] 结合得更紧密，因此 [1 + 2 :: [3]] 会被解析成
    [(1 + 2) :: [3]]，而非 [1 + (2 :: [3])]。

    （在 [.v] 文件中读到「[1 + (2 :: [3])]」这样的表达式时可能会觉得困惑。
    最内层括住 3 的方括号表示列表；而外层方括号用于指示「rocqdoc」工具
    将括号内容排版为代码而非普通文本，在生成的 HTML 文件中是不可见的。）

    上面的第二和第三个 [Notation] 声明引入了标准的方括号列表记法。
    第三个声明的右侧展示了在 Rocq 中声明 n 元记法的语法，
    以及将其转化为嵌套二元构造子序列的方法。

    再次提醒，若这些解析细节让你感到困惑，也不必担心：
    本课程所需的全部记法都会为你预先定义。 *)

(* ----------------------------------------------------------------- *)
(** *** 重复 *)

(** 接下来我们看几个用来构造和操作列表的函数。
    第一个是 [repeat] 函数，它接受一个数 [n] 和计数 [count]，
    返回一个长度为 [count]、每个元素都是 [n] 的列表。 *)

Fixpoint repeat (n count : nat) : natlist :=
  match count with
  | O => nil
  | S count' => n :: (repeat n count')
  end.

(* ----------------------------------------------------------------- *)
(** *** 长度 *)

(** [length] 函数用来计算列表的长度。 *)

Fixpoint length (l:natlist) : nat :=
  match l with
  | nil => O
  | h :: t => S (length t)
  end.

(* ----------------------------------------------------------------- *)
(** *** 追加 *)

(** [app] 函数用来连接（拼接）两个列表。 *)

Fixpoint app (l1 l2 : natlist) : natlist :=
  match l1 with
  | nil    => l2
  | h :: t => h :: (app t l2)
  end.

(** 由于下文中 [app] 随处可见，不妨将其定义为中缀运算符。 *)

Notation "x ++ y" := (app x y)
                     (right associativity, at level 60).

Example test_app1:             [1;2;3] ++ [4;5] = [1;2;3;4;5].
Proof. reflexivity. Qed.
Example test_app2:             nil ++ [4;5] = [4;5].
Proof. reflexivity. Qed.
Example test_app3:             [1;2;3] ++ nil = [1;2;3].
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** *** 表头与表尾 *)

(** 下面介绍列表上的两个运算：[hd] 返回列表的第一个元素
    （即「【表头|Head】」），[tl] 返回列表去掉第一个元素后的部分
    （即「【表尾|Tail】」）。由于空表没有表头，
    我们必须额外传入一个参数作为默认返回值。 *)

Definition hd (default : nat) (l : natlist) : nat :=
  match l with
  | nil => default
  | h :: t => h
  end.

Definition tl (l : natlist) : natlist :=
  match l with
  | nil => nil
  | h :: t => t
  end.

Example test_hd1:             hd 0 [1;2;3] = 1.
Proof. reflexivity. Qed.
Example test_hd2:             hd 0 [] = 0.
Proof. reflexivity. Qed.
Example test_tl:              tl [1;2;3] = [2;3].
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** *** 练习 *)

(** **** 练习： 2 stars，标准，特别有用 (list_funs)

    补全以下 [nonzeros]、[oddmembers] 和 [countoddmembers] 的定义；
    可参考随后的测试来理解它们各自的功能。 *)

Fixpoint nonzeros (l:natlist) : natlist
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_nonzeros:
  nonzeros [0;1;0;2;3;0;0] = [1;2;3].
  (* 在这里填写 *) Admitted.

Fixpoint oddmembers (l:natlist) : natlist
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_oddmembers:
  oddmembers [0;1;0;2;3;0;0] = [1;3].
  (* 在这里填写 *) Admitted.

(** 对于下一题 [countoddmembers]，我们给出的函数头使用关键字
    [Definition] 而非 [Fixpoint]。这样出题是为了鼓励你借助已有函数来实现它，
    而非自己编写递归定义。 *)

Definition countoddmembers (l:natlist) : nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_countoddmembers1:
  countoddmembers [1;0;3;1;4;5] = 4.
  (* 在这里填写 *) Admitted.

Example test_countoddmembers2:
  countoddmembers [0;2;4] = 0.
  (* 在这里填写 *) Admitted.

Example test_countoddmembers3:
  countoddmembers nil = 0.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (alternate)

    完成以下 [alternate] 的定义，它从两个列表中交替取出元素，合并成一个
    交错列表。更多具体示例见后面的测试。

    提示：[alternate] 有一种自然而优雅的定义，但无法满足 Rocq
    对 [Fixpoint] 必须「【结构上递归|Structurally Recursive】」的要求
    （如 [Basics] 一章所述）。若遇到困难，请考虑用之前学过的
    「多重模式」语法同时匹配两个列表。 *)

Fixpoint alternate (l1 l2 : natlist) : natlist
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_alternate1:
  alternate [1;2;3] [4;5;6] = [1;4;2;5;3;6].
  (* 在这里填写 *) Admitted.

Example test_alternate2:
  alternate [1] [4;5;6] = [1;4;5;6].
  (* 在这里填写 *) Admitted.

Example test_alternate3:
  alternate [1;2;3] [4] = [1;4;2;3].
  (* 在这里填写 *) Admitted.

Example test_alternate4:
  alternate [] [20;30] = [20;30].
  (* 在这里填写 *) Admitted.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 用列表实现口袋 *)

(** 【口袋|Bag】（也叫【多重集|Multiset】）类似于【集合|Set】，
    只是其中每个元素都可以出现多次。口袋可以用列表来表示。 *)

Definition bag := natlist.

(** **** 练习： 3 stars，标准，特别有用 (bag_functions)

    为口袋补全以下 [count]、[sum]、[add] 和 [member] 函数的定义。 *)

Fixpoint count (v : nat) (s : bag) : nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 这些命题都能通过 [reflexivity] 来证明。 *)

Example test_count1:              count 1 [1;2;3;1;4;1] = 3.
 (* 在这里填写 *) Admitted.
Example test_count2:              count 6 [1;2;3;1;4;1] = 0.
 (* 在这里填写 *) Admitted.

(** 多重集上的 [sum] 类似于集合上的 [union]：
    [sum a b] 包含 [a] 的所有元素以及 [b] 的所有元素。
    （数学家通常会以稍有不同的方式在多重集上定义【并集|Union】，
    即使用 max 而非 sum。这就是我们不将此操作称为 [union] 的原因。）

    此处函数头有意未给参数命名。请在不修改函数头的前提下，
    用一个已定义好的函数来实现 [sum]。 *)

Definition sum : bag -> bag -> bag
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_sum1:              count 1 (sum [1;2;3] [1;4;1]) = 3.
 (* 在这里填写 *) Admitted.

Definition add (v : nat) (s : bag) : bag
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_add1:                count 1 (add 1 [1;4;1]) = 3.
 (* 在这里填写 *) Admitted.
Example test_add2:                count 5 (add 1 [1;4;1]) = 0.
 (* 在这里填写 *) Admitted.

Fixpoint member (v : nat) (s : bag) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_member1:             member 1 [1;4;1] = true.
 (* 在这里填写 *) Admitted.

Example test_member2:             member 2 [1;4;1] = false.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (bag_more_functions)

    你可以把下面这些与 [bag] 有关的函数当作额外的练习。 *)

(** 若口袋中不含要移除的数，则对其调用 [remove_one] 不应改变其内容。
    （本练习为可选，但进阶班学生为完成后面的练习，需要写出 [remove_one] 的定义。） *)

Fixpoint remove_one (v : nat) (s : bag) : bag
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_remove_one1:
  count 5 (remove_one 5 [2;1;5;4;1]) = 0.
  (* 在这里填写 *) Admitted.

Example test_remove_one2:
  count 5 (remove_one 5 [2;1;4;1]) = 0.
  (* 在这里填写 *) Admitted.

Example test_remove_one3:
  count 4 (remove_one 5 [2;1;4;5;1;4]) = 2.
  (* 在这里填写 *) Admitted.

Example test_remove_one4:
  count 5 (remove_one 5 [2;1;5;4;5;1;4]) = 1.
  (* 在这里填写 *) Admitted.

Fixpoint remove_all (v:nat) (s:bag) : bag
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_remove_all1:  count 5 (remove_all 5 [2;1;5;4;1]) = 0.
 (* 在这里填写 *) Admitted.
Example test_remove_all2:  count 5 (remove_all 5 [2;1;4;1]) = 0.
 (* 在这里填写 *) Admitted.
Example test_remove_all3:  count 4 (remove_all 5 [2;1;4;5;1;4]) = 2.
 (* 在这里填写 *) Admitted.
Example test_remove_all4:  count 5 (remove_all 5 [2;1;5;4;5;1;4;5;1;4]) = 0.
 (* 在这里填写 *) Admitted.

Fixpoint included (s1 : bag) (s2 : bag) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_included1:              included [1;2] [2;1;4;1] = true.
 (* 在这里填写 *) Admitted.
Example test_included2:              included [1;2;2] [2;1;4;1] = false.
 (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (add_inc_count)

    向口袋中添加一个值，应该使该值的计数增加一。
    请将其陈述为一个定理，并在 Rocq 中证明它。 *)
(*
Theorem add_inc_count : ...
Proof.
  ...
Qed.
*)

(* 不要修改下面这行： *)
Definition manual_grade_for_add_inc_count : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 有关列表的论证 *)

(** 和数字一样，有些关于列表处理函数的简单性质仅通过化简就能证明。
    例如，对于下面这个定理，仅用 [reflexivity] 所做的化简就已经足够…… *)

Theorem nil_app : forall l : natlist,
  [] ++ l = l.
Proof. reflexivity. Qed.

(** ……因为 [[]] 被代入 [app] 定义中的「被检项」
    （即 [match] 要检查其值的表达式），整个 [match] 得以化简。 *)

(** 和数字一样，有时对列表做分类讨论（是否为空）也非常有用。 *)

Theorem tl_length_pred : forall l:natlist,
  pred (length l) = length (tl l).
Proof.
  intros l. destruct l as [| n l'].
  - (* l = nil *)
    reflexivity.
  - (* l = cons n l' *)
    reflexivity.  Qed.

(** 在这里，[nil] 情况能通过是因为我们定义了 [tl nil = nil]。
    而 [destruct] 策略的 [as] 注解引入了两个名字 [n] 和 [l']，
    分别对应 [cons] 构造子的两个参数（所构造列表的表头和表尾）。 *)

(** 然而一般来说，许多关于列表的有趣定理都需要用到归纳法来证明。
    接下来我们就会看到证明的方法。 *)

(** （一点说教：随着内容不断深入，若只【阅读】证明脚本，
    并不会有太大收获。搞清楚每一步的细节至关重要：你应当在
    Rocq 中单步执行这些证明，思考每一步在整个证明中的作用，
    否则做练习时会一头雾水。啰嗦完毕。） *)

(* ================================================================= *)
(** ** 对列表进行归纳 *)

(** 比起对自然数的归纳，读者可能对 [natlist] 这类数据类型的归纳证明较为陌生，
    不过基本思路同样简单。每个 [Inductive] 声明都定义了一组数据值，
    它们由所声明的构造子构造而成。
    例如，布尔值可由 [true] 或 [false] 构造；
    自然数可由 [O] 构造，或将 [S] 应用到另一个自然数上构造；
    列表可由 [nil] 构造，或将 [cons] 应用到一个自然数和另一个列表上构造。
    此外，归纳定义集合中的元素【只能】是构造子作用于其他项的结果。

    由此自然引出一种对归纳定义集合进行推理的方法：
    自然数要么是 [O]，要么是 [S] 应用到某个【更小】的自然数上；
    列表要么是 [nil]，要么是 [cons] 应用到某个数和某个【更小】的列表上，
    依此类推。因此，若某个命题 [P] 涉及列表 [l]，
    而我们想证明 [P] 对【一切】列表都成立，则可以这样推理：

    - 首先，证明当 [l] 为 [nil] 时 [P l] 成立。

    - 然后，假定 [P l'] 成立，证明当 [l] 为 [cons n l'] 时 [P l] 成立
      （其中 [n] 为某个自然数，[l'] 为某个更小的列表）。

    由于较大的列表总能分解为较小的列表并最终归结为 [nil]，
    这两步合在一起就证明了 [P] 对一切列表 [l] 成立。

    下面是个具体示例： *)

Theorem app_assoc : forall l1 l2 l3 : natlist,
  (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3).
Proof.
  intros l1 l2 l3. induction l1 as [| n l1' IHl1'].
  - (* l1 = nil *)
    reflexivity.
  - (* l1 = cons n l1' *)
    simpl. rewrite -> IHl1'. reflexivity.  Qed.

(** 注意，和对自然数归纳一样，此处 [induction] 策略的 [as...] 子句
    在 [cons] 情况中为更小的列表 [l1'] 对应的归纳假设取了名字。

    再次强调，若把 Rocq 证明当作静态文档来读，可能收获有限。
    在交互式 Rocq 会话中阅读证明时，每一步都能看到当前的目标和语境，
    而这些状态在写好的脚本里是看不到的。
    因此，写给人看的自然语言证明需要包含更多路标与提示，
    例如在第二种情况中明确提醒读者归纳假设是什么，以便读者跟上思路。 *)

(** 作为对比，以下为同一定理的非形式化证明。 *)

(** 【定理】：对所有列表 [l1]、[l2] 和 [l3]，
              [(l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)]。

   【证明】：对 [l1] 进行归纳。

   - 首先，假设 [l1 = []]。我们必须证明：

       ([] ++ l2) ++ l3 = [] ++ (l2 ++ l3),

     这可以通过展开 [++] 的定义得到。

   - 其次，设 [l1 = n::l1']，有：

       (l1' ++ l2) ++ l3 = l1' ++ (l2 ++ l3)

     （归纳假设）。我们必须证明：

       ((n :: l1') ++ l2) ++ l3 = (n :: l1') ++ (l2 ++ l3).

     根据 [++] 的定义，上式等价于：

       n :: ((l1' ++ l2) ++ l3) = n :: (l1' ++ (l2 ++ l3)),

     该式可通过我们的归纳假设立即证得。  [] *)

(* ----------------------------------------------------------------- *)
(** *** 泛化陈述 *)

(** 在某些情况下，为了用归纳法证明一个陈述，有必要对它进行泛化。
    直观地说，原因在于更一般的陈述也会产生更一般（更强）的归纳假设。
    若在证明中卡住，不妨退一步，看看能否证明一个更强的陈述。 *)

Theorem repeat_double_firsttry : forall c n: nat,
  repeat n c ++ repeat n c = repeat n (c + c).
Proof.
  intros c. induction c as [| c' IHc'].
  - (* c = 0 *)
    intros n. simpl. reflexivity.
  - (* c = S c' *)
    intros n. simpl.
    (*  现在我们似乎卡住了。IH 不能用来改写 [repeat n (c' + S c')]：
        它只适用于 [repeat n (c' + c')]。若此处的 IH 更宽泛一些
        （例如，适用于任意第二个加数），证明就能通过。 *)
Abort.

(** 为了得到一个更一般的归纳假设，我们可以像下面这样泛化该陈述： *)

Theorem repeat_plus: forall c1 c2 n: nat,
    repeat n c1 ++ repeat n c2 = repeat n (c1 + c2).
Proof.
  intros c1 c2 n.
  induction c1 as [| c1' IHc1'].
  - simpl. reflexivity.
  - simpl.
    rewrite <- IHc1'.
    reflexivity.
  Qed.

(* ----------------------------------------------------------------- *)
(** *** 反转列表 *)

(** 再看一个稍复杂的列表归纳证明示例：假设用 [app]
    定义一个反转列表的函数 [rev]： *)

Fixpoint rev (l:natlist) : natlist :=
  match l with
  | nil    => nil
  | h :: t => rev t ++ [h]
  end.

Example test_rev1:            rev [1;2;3] = [3;2;1].
Proof. reflexivity.  Qed.
Example test_rev2:            rev nil = nil.
Proof. reflexivity.  Qed.

(** 为了比之前的证明多一点挑战性，
    我们来证明反转列表不会改变其长度。
    首次尝试会在后继情况中卡住…… *)

Theorem rev_length_firsttry : forall l : natlist,
  length (rev l) = length l.
Proof.
  intros l. induction l as [| n l' IHl'].
  - (* l = nil *)
    reflexivity.
  - (* l = n :: l' *)
    (* 这种情况比较棘手。我们照常先做化简。 *)
    simpl.
    (* 现在我们好像卡住了：目标是一个涉及 [++] 的等式，
       但当前语境和全局环境中都没有可用的等式！
       用 IH 改写目标可以推进一点…… *)
    rewrite <- IHl'.
    (* ……但也仅此而已。 *)
Abort.

(** 要让证明继续推进，首次尝试不妨直接去证此刻缺少的那个陈述。
    但这次尝试会失败，因为归纳假设不够一般。 *)
Theorem app_rev_length_S_firsttry: forall l n,
  length (rev l ++ [n]) = S (length (rev l)).
Proof.
  intros l. induction l as [| m l' IHl'].
  - (* l = [] *)
    intros n. simpl. reflexivity.
  - (* l = m:: l' *)
    intros n. simpl.
    (* IHl' 不适用。 *)
Abort.

(** 结果发现，上面的引理比实际需要的更特殊。我们可以强化该引理，
    使其不仅适用于反转后的列表，也适用于一般列表。 *)
Theorem app_length_S: forall l n,
  length (l ++ [n]) = S (length l).
Proof.
  intros l n. induction l as [| m l' IHl'].
  - (* l = [] *)
    simpl. reflexivity.
  - (* l = m:: l' *)
    simpl.
    rewrite IHl'.
    reflexivity.
Qed.

(** 现在我们可以完成原来的证明。 *)

Theorem rev_length : forall l : natlist,
  length (rev l) = length l.
Proof.
  intros l. induction l as [| n l' IHl'].
  - (* l = nil *)
    reflexivity.
  - (* l = cons *)
    simpl.
    rewrite -> app_length_S.
    rewrite -> IHl'.
    reflexivity.
Qed.

(** 注意，上面证明的 [app_length_S] 引理相当局限，
    要求第二个列表只含一个元素。我们可以为任意两个列表证明一个更一般的版本。 *)
Theorem app_length : forall l1 l2 : natlist,
  length (l1 ++ l2) = (length l1) + (length l2).
Proof.
  (* 已在课上完成 *)
  intros l1 l2. induction l1 as [| n l1' IHl1'].
  - (* l1 = nil *)
    reflexivity.
  - (* l1 = cons *)
    simpl. rewrite -> IHl1'. reflexivity.  Qed.

(** 作为对比，以下是这两个定理的非形式化证明：

    【定理】：对于所有的列表 [l1] 和 [l2]，
       [length (l1 ++ l2) = length l1 + length l2]。

    【证明】：对 [l1] 进行归纳。

    - 首先，假设 [l1 = []]。我们必须证明

        length ([] ++ l2) = length [] + length l2,

      根据 [length]、[++] 和 [plus] 的定义，上式显然可得。

    - 其次，假设 [l1 = n::l1']，并且

        length (l1' ++ l2) = length l1' + length l2.

      我们必须证明

        length ((n::l1') ++ l2) = length (n::l1') + length l2.

      根据 [length] 和 [++] 的定义以及归纳假设，上式显然可得。 [] *)

(** 【定理】：对所有列表 [l]，[length (rev l) = length l]。

    【证明】：对 [l] 进行归纳。

      - 首先，假设 [l = []]。我们必须证明

          length (rev []) = length [],

        根据 [length] 和 [rev] 的定义，上式显然可得。

      - 其次，假设 [l = n::l']，并且

          length (rev l') = length l'.

        我们必须证明

          length (rev (n :: l')) = length (n :: l').

        根据 [rev] 的定义，上式可归结为

          length ((rev l') ++ [n]) = S (length l')

        根据之前的引理，此式等同于

          length (rev l') + length [n] = S (length l').

        根据归纳假设和 [length] 的定义，上式显然可得。 [] *)

(** 这些证明的风格实在冗长而迂腐。读上几段之后，我们会发现：
    少给细节、只突出不明显的步骤，反而更容易跟上证明；
    其余细节可以在脑中补全，必要时还可以写在草稿纸上。
    下面用更紧凑的风格重写上面的证明： *)

(** 【定理】：对所有列表 [l]，[length (rev l) = length l]。

    【证明】：首先，对 [l] 直接归纳即可看出，[length (l ++ [n]) = S (length l)]
    对一切 [l] 成立。随后再次对 [l] 归纳，并在 [l = n'::l'] 的情况中结合
    上述结论与归纳假设，主性质即可得证。 [] *)

(** 哪种风格更合适，取决于预期读者的水平，
    以及手头的证明与读者已经熟悉的证明有多相似。
    就当前学习而言，最好先采用较为详尽的风格，以便把细节交代清楚。 *)

(* ================================================================= *)
(** ** [Search] 搜索 *)

(** 我们已经见过许多证明会引用先前证过的定理（例如通过 [rewrite]）。
    但要引用一条定理，必须先知道它的名字。
    事实上，光要记住哪些定理已经证过就已经很难了，更别说它们的名字。

    Rocq 的 [Search] 指令在这方面非常实用。

    假设你忘了某条关于 [rev] 的定理叫什么名字，执行 [Search rev] 会让 Rocq
    列出所有涉及 [rev] 的定理。 *)

Search rev.

(** 再如，假设你忘了「加法满足交换律」那条定理的名字，
    就可以用搜索模式查找所有形如 [_ + _ = _ + _] 的定理。 *)

Search (_ + _ = _ + _).

(** 你会看到很多结果，其中几乎全都来自标准库。要缩小范围，
    可以在特定的【模块|Module】中搜索： *)

Search (_ + _ = _ + _) inside Induction.

(** 你也可以在搜索模式中使用变量而非【通配符|Wildcard】，
    从而让搜索更加精确： *)

Search (?x + ?y = ?y + ?x).

(** （变量前面的问号是必需的，用于表明它是搜索模式中的变量，
    而非一个已定义且当前在作用域内的【标识符|Identifier】。） *)

(** 在接下来的学习中，请善用 [Search]，它能为你节省大量时间！

    你的 IDE 很可能也内置了辅助搜索功能。例如，在 VSRocq 中，
    可以按 [Command-Control-K] 打开搜索标签页。 *)

(* ================================================================= *)
(** ** 列表练习，第一部分 *)

(** **** 练习： 3 stars，标准 (list_exercises)

    更多列表练习： *)

Theorem app_nil_r : forall l : natlist,
  l ++ [] = l.
Proof.
  (* 在这里填写 *) Admitted.

Theorem rev_app_distr: forall l1 l2 : natlist,
  rev (l1 ++ l2) = rev l2 ++ rev l1.
Proof.
  (* 在这里填写 *) Admitted.

(** 【对合|Involution】是指以自身为逆函数的函数。
    也就是说，将其应用两次会得到原来的输入。 *)
Theorem rev_involutive : forall l : natlist,
  rev (rev l) = l.
Proof.
  (* 在这里填写 *) Admitted.

(** 下一道练习有一个简短的解法。
    若你发现自己越绕越乱，不妨退一步，寻找更简单的做法。 *)

Theorem app_assoc4 : forall l1 l2 l3 l4 : natlist,
  l1 ++ (l2 ++ (l3 ++ l4)) = ((l1 ++ l2) ++ l3) ++ l4.
Proof.
  (* 在这里填写 *) Admitted.

(** 一道关于 [nonzeros] 实现的练习： *)

Lemma nonzeros_app : forall l1 l2 : natlist,
  nonzeros (l1 ++ l2) = (nonzeros l1) ++ (nonzeros l2).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (eqblist)

    补全 [eqblist] 的定义，它逐项比较列表中的数字，判断两个列表是否相等。
    证明对所有列表 [l]，[eqblist l l] 都返回 [true]。 *)

Fixpoint eqblist (l1 l2 : natlist) : bool
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_eqblist1 :
  (eqblist nil nil = true).
 (* 在这里填写 *) Admitted.

Example test_eqblist2 :
  eqblist [1;2;3] [1;2;3] = true.
(* 在这里填写 *) Admitted.

Example test_eqblist3 :
  eqblist [1;2;3] [1;2;4] = false.
 (* 在这里填写 *) Admitted.

Theorem eqblist_refl : forall l:natlist,
  true = eqblist l l.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 列表练习，第二部分 *)

(** 下面几个简单的引理将用于证明你定义的口袋的性质。 *)

(** **** 练习： 1 star，标准 (count_member_nonzero) *)
Theorem count_member_nonzero : forall (s : bag),
  1 <=? (count 1 (1 :: s)) = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 下面这条关于 [leb] 的引理可助你完成下一个证明
    （它在后面的章节中也很有用）。 *)

Theorem leb_n_Sn : forall n,
  n <=? (S n) = true.
Proof.
  intros n. induction n as [| n' IHn'].
  - (* 0 *)
    simpl.  reflexivity.
  - (* S n' *)
    simpl.  rewrite IHn'.  reflexivity.  Qed.

(** 在做下一个练习前，请确认你已经将上面 [remove_one] 的定义补充完毕。 *)
(** **** 练习： 3 stars，高级 (remove_does_not_increase_count) *)
Theorem remove_does_not_increase_count: forall (s : bag),
  (count 0 (remove_one 0 s)) <=? (count 0 s) = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (bag_count_sum)

    写下一条关于口袋的有趣定理 [bag_count_sum]，其中用到函数 [count] 和 [sum]，
    并在 Rocq 中证明它。（你可能会发现，该证明的难度取决于你如何定义 [count]！

    提示：若你使用 [=?] 定义了 [count]，则可能会发现 [destruct]
    可以作用于任意表达式，而不仅仅是简单的标识符。）
*)
(* 在这里填写

    [] *)

(** **** 练习： 3 stars，高级 (involution_injective) *)

(** 证明每个对合都是【单射|Injective】。

    我们在上面的 [rev_involutive] 中定义了对合。一个单射函数
    是一一对应的：它将不同的输入映射到不同的输出，不会发生任何冲突。 *)

Theorem involution_injective : forall (f : nat -> nat),
    (forall n : nat, n = f (f n)) -> (forall n1 n2 : nat, f n1 = f n2 -> n1 = n2).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，高级 (rev_injective)

    证明 [rev] 是单射。不要用归纳法，那会很难；请复用你在
    [involution_injective] 中用过的同一种证明技巧。（不过，别想把那道练习
    直接当作引理来用：两者的类型并不相同！） *)

Theorem rev_injective : forall (l1 l2 : natlist),
  rev l1 = rev l2 -> l1 = l2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 可选类型 *)

(** 假设要写一个函数，返回某个列表的第 [n] 个元素。若赋予它类型
    [nat -> natlist -> nat]，则当列表过短时，我们仍须返回某个数…… *)

Fixpoint nth_bad (l:natlist) (n:nat) : nat :=
  match l with
  | nil => 42
  | a :: l' => match n with
               | 0 => a
               | S n' => nth_bad l' n'
               end
  end.

(** 这种方案并不理想：若 [nth_bad] 返回 [42]，
    我们无法判断这个 [42] 究竟是列表中原本的值，还是因参数不当（例如列表过短）
    返回的默认值。更好的做法是修改 [nth_bad] 的返回类型，
    使其包含一个表示错误的值。
    我们将这个新类型称为 [natoption]。 *)

Inductive natoption : Type :=
  | Some (n : nat)
  | None.

(* 注意，我们沿用 Rocq 标准库的定义，将构造子名称 [None] 和 [Some]
   首字母大写。一般来说，构造子（及变量）名称既可以大写字母开头，
   也可以小写字母开头。 *)

(** 随后，我们可以修改上述 [nth_bad] 的定义，使其在列表过短时返回
    [None]，而在列表足够长且第 [n] 个元素为 [a] 时返回 [Some a]。
    我们将这个新函数称为 [nth_error]，以表明它可能产生错误。

    （如这里所见，归纳定义的构造子允许首字母大写。） *)

Fixpoint nth_error (l:natlist) (n:nat) : natoption :=
  match l with
  | nil => None
  | a :: l' => match n with
               | O => Some a
               | S n' => nth_error l' n'
               end
  end.

Example test_nth_error1 : nth_error [4;5;6;7] 0 = Some 4.
Proof. reflexivity. Qed.
Example test_nth_error2 : nth_error [4;5;6;7] 3 = Some 7.
Proof. reflexivity. Qed.
Example test_nth_error3 : nth_error [4;5;6;7] 9 = None.
Proof. reflexivity. Qed.

(** （在 HTML 版本中，这些样板式的证明默认折叠。若想查看详情，请点击小方格。） *)

(** 下面的函数从 [natoption] 中提取 [nat]，并在 [None] 情况下返回给定的默认值。 *)

Definition option_elim (d : nat) (o : natoption) : nat :=
  match o with
  | Some n' => n'
  | None => d
  end.

(** **** 练习： 2 stars，标准 (hd_error)

    用同样的思路修正之前的 [hd] 函数，使其不必再为 [nil] 情况提供默认值。 *)

Definition hd_error (l : natlist) : natoption
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example test_hd_error1 : hd_error [] = None.
 (* 在这里填写 *) Admitted.

Example test_hd_error2 : hd_error [1] = Some 1.
 (* 在这里填写 *) Admitted.

Example test_hd_error3 : hd_error [5;6] = Some 5.
 (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，可选 (option_elim_hd)

    此练习能帮助你在新的 [hd_error] 和旧的 [hd] 之间建立联系。 *)

Theorem option_elim_hd : forall (l:natlist) (default:nat),
  hd default l = option_elim default (hd_error l).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

End NatList.

(* ################################################################# *)
(** * 偏映射 *)

(** 最后，作为在 Rocq 中定义数据结构的收尾示例，
    下面给出一个简单的【偏映射|Partial Map】类型，
    它类似于大多数编程语言中的映射或字典。 *)

(** 首先定义一个归纳类型 [id]，用作偏映射的「键」。 *)

Inductive id : Type :=
  | Id (n : nat).

(** 在内部，[id] 只是一个数。
    但用标签 [Id] 将自然数包装成独立的新类型，
    不仅让定义更易读，也保留了日后按需更改底层表示的灵活性。 *)

(** 我们还需要一个判断 [id] 是否相等的测试： *)

Definition eqb_id (x1 x2 : id) :=
  match x1, x2 with
  | Id n1, Id n2 => n1 =? n2
  end.

(** **** 练习： 1 star，标准 (eqb_id_refl) *)
Theorem eqb_id_refl : forall x, eqb_id x x = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 现在来定义偏映射类型： *)

Module PartialMap.
Export NatList.  (* 让来自 NatList 的定义可以在这里使用 *)

Inductive partial_map : Type :=
  | empty
  | record (i : id) (v : nat) (m : partial_map).

(** 此声明可以读作：「构造 [partial_map] 有两种方式：
    用构造子 [empty] 表示空的偏映射；
    或将构造子 [record] 应用到一个键、一个值以及一个已有的 [partial_map] 上，
    构造出新增了一条键值映射的 [partial_map]。」 *)

(** [update] 函数通过新记录遮蔽旧记录来覆写偏映射中给定键的条目
    （若该键尚不存在，则直接新增一条记录）。 *)

Definition update (d : partial_map)
                  (x : id) (value : nat)
                  : partial_map :=
  record x value d.

(** 最后，[find] 函数在 [partial_map] 中查找给定的键。若找不到该键，
    则返回 [None]；若该键与 [val] 关联，则返回 [Some val]。
    若有多条记录将同一个键关联到值，[find] 会返回它最先遇到的那一条。 *)

Fixpoint find (x : id) (d : partial_map) : natoption :=
  match d with
  | empty         => None
  | record y v d' => if eqb_id x y
                     then Some v
                     else find x d'
  end.

(** **** 练习： 1 star，标准 (update_eq) *)
Theorem update_eq :
  forall (d : partial_map) (x : id) (v: nat),
    find x (update d x v) = Some v.
Proof.
 (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (update_neq) *)
Theorem update_neq :
  forall (d : partial_map) (x y : id) (o: nat),
    eqb_id x y = false -> find x (update d y o) = find x d.
Proof.
 (* 在这里填写 *) Admitted.
(** [] *)
End PartialMap.

(* 2026-12-06 05:43 *)
