(** * Trie: 数值表示与高效查找表 *)

(* ################################################################# *)
(** * 函数式编程中的 LogN 代价 *)

(** 与【指令式|Imperative】算法相比，纯函数式算法有时会承受 logN 量级的渐近
  减速。原因在于指令式程序可以在常数时间内完成【索引数组更新|Indexed Array Update】，
  而函数式程序无法做到这一点。

  举个例子：给出一个算法，用于检测包含 N 个整数（每个整数都在 0..2N 范围内）的
  序列中的重复值。若写成指令式程序，有一个非常简单的线性时间算法：

  collisions=0;
  for (i=0; i<2N; i++)
     a[i]=0;
  for (j=0; j<N; j++) {
     i = input[j];
     if (a[i] != 0)
       collisions++;
     a[i]=1;
  }
  return collisions;

  在函数式程序中，我们必须将 [a[i]=1] 替换为对【有限映射|Finite Map】的更新。
  若使用 [Maps.v] 中低效的映射，每次查找与更新在最坏情况下都需要线性时间，
  整个算法就是二次时间。若使用平衡【二叉搜索树|Binary Search Tree】
  （[Redblack.v]），每次查找与更新在最坏情况下需要 logN 时间，整个算法耗时
  NlogN。将 O(NlogN) 与 O(N) 对比，可见使用有限映射的函数式实现带来了 logN 的
  渐近性能代价。这种代价不仅出现在这个「查重」算法中，而且出现在任何依赖数组
  随机访问的算法中。

  避免这一问题的方法之一，是使用诸如 ML 这种并非纯粹函数式的语言所提供的指令式
  （数组）特性。但这并非真正的函数式程序！特别地，在【《已验证的函数式算法》】中，
  我们依赖纯函数式程序【易处理的证明论|Tractable Proof Theory】来证明程序的
  正确性；若使用 ML 的非函数式特性，这种证明风格就行不通了。我们将不得不改用
  【霍尔逻辑|Hoare Logic】之类的方法（参见【《软件基础》】第二卷中的 [Hoare.v]），
  而那【远远】没有那么优雅。

  另一种选择是使用专为指令式编程设计的纯函数式编程语言：带有 IO 单子的 Haskell。
  IO 单子为高效的随机访问数组提供了纯函数式接口。这或许是一种合理的途径，但本章
  不会涉及。

  在这里，我们接受 logN 的代价，并专注于缩小「常数因子」：也就是说，至少让我们
  拥有高效的函数式有限映射。

  [Extract] 展示了一种方法：使用 OCaml 整数。其优点在于常数时间的大于比较。
  缺点则有三点：（1）必须确保在 Coq 中对其正确公理化，否则证明将不可靠；
  （2）难以对加法、乘法、减法进行公理化，因为 OCaml 整数在发生 31 位（或 63 位）
  溢出时，其行为不同于「数学意义上的」整数；
  （3）【只能】在 OCaml 中运行程序，而无法在 Coq 内部运行。

  因此，让我们考察另一种在 Coq 中相当标准的方法：在 Coq 中构造任意精度的二进制数，
  使其加法、减法和比较操作均在 logN 时间内完成。 *)

(* ################################################################# *)
(** * 一个慢得离谱的简单程序 *)

From Stdlib Require Import Strings.String.  (* 用于人工评分 *)
From Stdlib Require Import ZArith.
From Stdlib Require Import PArith.
From VFA Require Import Perm.
From VFA Require Import Maps.
Import FunctionalExtensionality.

Module VerySlow.

Fixpoint loop (input: list nat) (c: nat) (table: total_map bool) : nat :=
  match input with
  | nil => c
  | a::al => if table a
                  then loop al (c+1) table
                  else loop al c (t_update table a true)
 end.

Definition collisions (input: list nat) : nat :=
       loop input 0 (t_empty false).

Example collisions_pi: collisions [3;1;4;1;5;9;2;6] = 1.
Proof. reflexivity. Qed.

(** 这个程序需要立方时间 O(N^3)。假设重复元素很少，甚至完全没有重复。
      [loop] 会执行 [N] 次迭代，每次迭代执行一次 [table] 查找，大多数迭代
      还会执行一次 [t_update]，而这些操作每次都要进行 [N] 次比较。[table]
      的平均长度（即元素个数）仅为 N/2，且（若重复很少）查找操作必须遍历
      整个列表，因此每次迭代实际上只做 [N/2] 次比较而非 [N] 次；但在渐近分析中
      我们忽略常数因子。

      到此为止，这似乎是一个二次时间算法 O(N^2)。然而，比较 Coq 自然数是否
      相等同样需要 O(N) 时间： *)

Print eqb.
 (* fix eqb (n m : nat) {struct n} : bool :=
  match n with
  | 0 => match m with 0 => true | S _ => false end
  | S n1 => match m with 0 => false | S m1 => eqb n1 m1 end
  end *)

(** 记住，[nat] 是一种【一元表示|Unary Representation】，其 [S] 构造子的数量与
     所表示的数值成正比！ *)

End VerySlow.

(* ################################################################# *)
(** * 高效的正整数

    我们可以做得更好，也【必须】做得更好。事实上，Coq 的整数类型 [Z] 采用的是
     【二进制表示|Binary Representation】（而非一元表示），因此 [plus] 和 [leq]
     等操作的时间与比特位数成线性关系，也就是说与数值大小成对数关系。下面我们来
     探索 [Z] 是如何构造的。 *)

Module Integers.

(** 我们从正整数开始。 *)

Inductive positive : Set :=
  | xI : positive -> positive
  | xO : positive -> positive
  | xH : positive.

(** 一个正整数要么是
     -    1，即 [xH]
     -    0+2n，即 [xO n]
     -    1+2n，即 [xI n]。
    例如，10 是 0+2(1+2(0+2(1)))。
*)

Definition ten := xO (xI (xO xH)).

(** 要将 [positive] 数解释为 [nat]，可以定义： *)

Fixpoint positive2nat (p: positive) : nat :=
  match p with
  | xI q => 1 + 2 * positive2nat q
  | xO q => 0 + 2 * positive2nat q
  | xH => 1
 end.

Eval compute in positive2nat ten.  (* = 10 : nat *)

(** 我们可以将正整数的二进制表示看作由 [xO]（表示 0）与 [xI/xH]（表示 1）
    构成的【反向】序列。因此，10 的二进制表示就是 1010。 *)

Fixpoint print_in_binary (p: positive) : list nat :=
  match p with
  | xI q => print_in_binary q ++ [1]
  | xO q =>print_in_binary q ++ [0]
  | xH => [1]
 end.

Eval compute in print_in_binary ten.  (*  = [1; 0; 1; 0] *)

(** 观察「二进制表示」的另一种方式，是为 [xI] 和 [xO] 定义如下后缀记法： *)

Notation "p ~ 1" := (xI p).
Notation "p ~ 0" := (xO p).

Print ten. (* = xH~0~1~0 : positive *)

(** 话说回来，我们为什么要用正整数呢？既然巴比伦人早在 2300 年前就发明了零，
    使用从 1 开始的数系似乎有点过时。

    原因在于，若同一个数在数系中存在多种不同表示，会带来极大的不便。首先，我们
    不想操心 00110=110 这样的问题。其次，当我们将其扩展到带「负号」的整数时，
    也不必操心 -0 = +0。 *)

(** 求二进制数的后继（即加 1）时，我们从低位向高位处理，直到遇到一个 0 位。 *)

Fixpoint succ x :=
  match x with
    | p~1 => (succ p)~0
    | p~0 => p~1
    | xH => xH~0
  end.

(** 对二进制数求和时，我们从低位向高位逐位计算，并维护进位。 *)

Fixpoint addc (carry: bool) (x y: positive) {struct x} : positive :=
  match carry, x, y with
    | false, p~1, q~1 => (addc true p q)~0
    | false, p~1, q~0 => (addc false p q)~1
    | false, p~1, xH => (succ p)~0
    | false, p~0, q~1 => (addc false p q)~1
    | false, p~0, q~0 => (addc false p q)~0
    | false, p~0, xH => p~1
    | false, xH, q~1 => (succ q)~0
    | false, xH, q~0 => q~1
    | false, xH, xH => xH~0
    | true, p~1, q~1 => (addc true p q)~1
    | true, p~1, q~0 => (addc true p q)~0
    | true, p~1, xH => (succ p)~1
    | true, p~0, q~1 => (addc true p q)~0
    | true, p~0, q~0 => (addc false p q)~1
    | true, p~0, xH => (succ p)~0
    | true, xH, q~1 => (succ q)~1
    | true, xH, q~0 => (succ q)~0
    | true, xH, xH => xH~1
  end.

Definition add (x y: positive) : positive := addc false x y.

(** 在本章其余部分，你可以使用 [lia]，而不必「手工」证明算术结论。

    但从概念上讲，这其实有点像走捷径：[lia] 所执行的算术推理，依赖于标准库中
    [Z] 和 [positive] 等数值表示以及 [add] 等相关操作的正确性。因此，在 Rocq
    标准库中，像下面这样的引理是先被证明的，之后才在其之上构建 [lia]。

    尽管如此，这里仍允许使用 [lia]，以便你可以专注于算法及其正确性，而非繁琐的
    常规算术推导。 *)

(** **** 练习： 2 stars，标准 (succ_correct) *)
Lemma succ_correct: forall p,
   positive2nat (succ p) = S (positive2nat p).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (addc_correct) *)

Lemma addc_correct: forall (c: bool) (p q: positive),
   positive2nat (addc c p q) =
        (if c then 1 else 0) + positive2nat p + positive2nat q.
Proof.
(* 在这里填写 *) Admitted.

Theorem add_correct: forall (p q: positive),
   positive2nat (add p q) = positive2nat p + positive2nat q.
Proof.
intros.
unfold add.
apply addc_correct.
Qed.
(** [] *)

(** 断言：正整数上的 [add] 函数在最坏情况下的时间与结果以 2 为底的对数成正比。

    我们无法在 Coq 中证明这一点，因为 Coq 没有用于执行的代价模型，但可以进行
    非形式化证明。注意 [addc] 在 [p] 上是结构上递归的，即递归调用的次数至多为
    [p] 的结构高度，这等于 [p] 以 2 为底的对数（向上取整）。最后一次调用可能会
    调用 [succ q]，它在 [q] 上是结构上递归的，而此处的实参 [q] 是原始 [q] 剥离了
    与 [p] 的高度相等数量的构造子之后剩下的部分。
*)

(** 为了在正整数上实现比较算法，若我们不仅计算「小于 / 不小于」，而是直接计算
    「小于 / 等于 / 大于」，递归（Fixpoint）会更容易实现。为表达这些选择，我们
    使用一个归纳数据类型。 *)

Inductive comparison : Set :=
    Eq : comparison | Lt : comparison | Gt : comparison.

(** **** 练习： 5 stars，标准 (compare_correct) *)
Fixpoint compare x y {struct x}:=
  match x, y with
    | p~1, q~1 => compare p q
    | p~1, q~0 => match compare p q with Lt => Lt | _ => Gt end
    | p~1, xH => Gt

  (* 删除此分支！请替换为真正有效的分支。 *)
    | _, _ => Lt
  end.

Lemma positive2nat_pos:
 forall p, positive2nat p > 0.
Proof.
intros.
induction p; simpl; lia.
Qed.

Theorem compare_correct:
 forall x y,
  match compare x y with
  | Lt => positive2nat x < positive2nat y
  | Eq => positive2nat x = positive2nat y
  | Gt => positive2nat x > positive2nat y
 end.
Proof.
induction x; destruct y; simpl.
(* 在这里填写 *) Admitted.
(** [] *)

(** 断言：[compare x y] 的耗时与 [x] 以 2 为底的对数成正比。
     证明：它在 [x] 的高度上是结构归纳的。 *)

(* ================================================================= *)
(** ** Coq 的整数类型 [Z]

    Coq 的整数类型是由正整数构造出来的： *)

Inductive Z : Set :=
  | Z0 : Z
  | Zpos : positive -> Z
  | Zneg : positive -> Z.

(** 我们可以为 [Z] 上的操作（如 [add]、[subtract]、[compare] 等）构造高效
   （logN 时间）的算法。这些算法会调用 [positive] 上的高效算法。

   这里不再展示这些算法，因为本章接下来将转向正整数上的高效映射。 *)

End Integers.  (* 隐藏我们对 [positive] 的实验 *)

(** 类型 [positive] 和 [Z] 都是 Coq 标准库的一部分。由于我们在文件开头导入了
   [PArith] 和 [ZArith]，因此可以直接在这里访问它们。 *)

Print positive.  (* 来自 Coq 标准库：
  Inductive positive : Set :=
  |  xI : positive -> positive
  | xO : positive -> positive
  | xH : positive *)

Check Pos.compare.  (*   : positive -> positive -> comparison *)
Check Pos.add. (* : positive -> positive -> positive *)

Check Z.add. (* : Z -> Z -> Z *)

(* ================================================================= *)
(** ** 从 [N*N*N] 到 [N*N*logN] *)

(** 该程序的运行时间为 [(N^2)*(log N)]。[loop] 执行 [N] 次迭代；表查找执行
    [O(N)] 次比较，而每次比较耗时 [O(log N)]。 *)

Module RatherSlow.

Definition total_mapz (A: Type) := Z -> A.

Definition empty {A:Type} (default: A) : total_mapz A := fun _ => default.
Definition update {A:Type} (m : total_mapz A)
                    (x : Z) (v : A) :=
  fun x' => if Z.eqb x x' then v else m x'.

Fixpoint loop (input: list Z) (c: Z) (table: total_mapz bool) : Z :=
  match input with
  | nil => c
  | a::al => if table a
                  then loop al (c+1) table
                  else loop al c (update table a true)
 end.

Definition collisions (input: list Z) := loop input 0 (empty false).

Example collisions_pi: collisions [3;1;4;1;5;9;2;6]%Z = 1%Z.
Proof. reflexivity. Qed.

End RatherSlow.

(* ================================================================= *)
(** ** 从 [N*N*logN] 到 [N*logN*logN] *)

(** 我们可以使用键类型为 [Z] 的平衡二叉搜索树（【红黑树|Red-Black Tree】）。
   此时 [loop] 执行 [N] 次迭代；表查找执行 [O(logN)] 次比较，每次比较耗时
   [O(log N)]。总体而言，渐近运行时间为 [N*(logN)^2]。 *)

(* ################################################################# *)
(** * 前缀树：正二进制数上的高效查找表 *)

(** 二叉搜索树非常好用，因为它们可以实现从【任何】全序类型到任意其他类型的
    【查找表|Lookup Table】。但当键的类型明确是（中小规模的）整数时，我们
    可以采用更专门的表示方式。

    类比指令式编程语言（C、Java、ML）：当表的索引是某个范围内的整数时，可以
    使用数组；当键不是整数时，则必须使用哈希表或二叉搜索树之类的结构。

    【前缀树|Trie】是一种边上标有字母表中字母的树，查找一个词时只需沿该词的
    连续字母所标记的边向下走即可。事实上，前缀树是
    【确定有限自动机|Deterministic Finite Automaton】（DFA）的一种特例，
    其结构恰好是一棵树而非更一般的图。

   【二进制前缀树|Binary Trie】是指字母表仅为 {0,1} 的前缀树。其中的「词」
   是一个比特位序列，即一个二进制数。要查找「词」10001，可将 0 作为「向左走」
   的信号，将 1 作为「向右走」的信号。

   我们使用的二进制数类型为 [positive]： *)

Print positive.
(* Inductive positive : Set :=
    xI : positive -> positive
 | xO : positive -> positive
 | xH : positive *)

Goal   10%positive = xO (xI (xO xH)).
Proof. reflexivity. Qed.

(** 给定一个 [positive] 数（例如 10），我们将从左到右读取 [xO]/[xI] 构造子
   （即从低位到高位），以 [xO] 为向左走的信号，以 [xI] 为向右走的信号，
   并以 [xH] 为停止的信号。 *)

Inductive trie (A : Type) :=
    | Leaf : trie A
    | Node : trie A -> A -> trie A -> trie A.
Arguments Leaf {A}.
Arguments Node {A} _ _ _.

Definition trie_table (A: Type) : Type := (A * trie A)%type.

Definition empty {A: Type} (default: A) : trie_table A :=
      (default, Leaf).

Fixpoint look {A: Type} (default: A) (i: positive) (m: trie A): A :=
    match m with
    | Leaf => default
    | Node l x r =>
        match i with
        | xH => x
        | xO i' => look default i' l
        | xI i' => look default i' r
        end
    end.

Definition lookup {A: Type} (i: positive) (t: trie_table A) : A :=
   look (fst t) i (snd t).

Fixpoint ins {A: Type} default (i: positive) (a: A) (m: trie A): trie A :=
    match m with
    | Leaf =>
        match i with
        | xH => Node Leaf a Leaf
        | xO i' => Node (ins default i' a Leaf) default Leaf
        | xI i' => Node Leaf default (ins default i' a Leaf)
        end
    | Node l o r =>
        match i with
        | xH => Node l a r
        | xO i' => Node (ins default i' a l) o r
        | xI i' => Node l o (ins default i' a r)
        end
    end.

Definition insert {A: Type} (i: positive) (a: A) (t: trie_table A)
                 : trie_table A :=
  (fst t, ins (fst t) i a (snd t)).

Definition three_ten : trie_table bool :=
 insert 3 true (insert 10 true (empty false)).

Eval compute in three_ten.
(* = (false,
        Node (Node Leaf false (Node (Node Leaf true Leaf) false Leaf))
                 false
                 (Node Leaf true Leaf))
     : trie_table bool  *)

Eval compute in
   map (fun i => lookup i three_ten) [3;1;4;1;5]%positive.
(*      = [true; false; false; false; false]  : list bool *)

(* ================================================================= *)
(** ** 从 [N*logN*logN] 到 [N*logN] *)

Module FastEnough.

Fixpoint loop (input: list positive) (c: nat) (table: trie_table bool) : nat :=
  match input with
  | nil => c
  | a::al => if lookup a table
                  then loop al (1+c) table
                  else loop al c (insert a true table)
 end.

Definition collisions (input: list positive) := loop input 0 (empty false).

Example collisions_pi: collisions [3;1;4;1;5;9;2;6]%positive = 1.
Proof. reflexivity. Qed.

End FastEnough.

(** 这个程序耗时 [O(N log N)]：循环执行 [N] 次迭代，[lookup] 耗时 [log N]，
    [insert] 耗时 [log N]。有人可能会担心 [1+c] 是在自然数（一元表示）上计算的，
    但它一步就会求值为 [S c]，无论 [c] 有多大都只需常数时间。在「现实生活」中，
    人们或许会建议用 [Z] 而非 [nat] 来表示变量 [c]；在这种情况下，[1+c] 在最坏
    情况下耗时 [log N]，在平均情况下耗时为常数。 *)

(** **** 练习： 2 stars，标准 (successor_of_Z_constant_time)

    请解释为什么带进位的二进制整数求后继操作的平均时间是常数时间。你可以假定
     输入的整数是随机的（在 1 到 N 上均匀分布），也可以假定我们从 1 开始迭代求
     后继，使得从 1 到 N 的每个数恰好被访问一次，任选其一即可。 *)

(* [在此处解释]
*)
(* 不要修改下面这行： *)
Definition manual_grade_for_successor_of_Z_constant_time : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 证明前缀树表的正确性 *)

(** 前缀树表只是 [Maps] 【抽象数据类型|Abstract Data Type】的另一种实现。
     我们需要证明的内容与常规 ADT 相同：定义【表示不变式|Representation Invariant】，
     定义【抽象关系|Abstraction Relation】，并证明各个操作保持不变式与抽象关系。

     我们确实会这样做，但这次采取不同的思路。我们不再根据数据结构中的直观形态来
     定义一个「自然」的抽象关系，而是定义一个意为「所得即所取」的抽象关系。这同样
     行得通，但意味着我们将工作转移到了直接证明 [lookup] 与 [insert] 操作之间关系
     的若干性质上。 *)

(* ================================================================= *)
(** ** 关于 [lookup] 与 [insert] 之间关系的引理 *)

(** **** 练习： 1 star，标准 (look_leaf) *)
Lemma look_leaf:
 forall A (a:A) j, look a j Leaf = a.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (look_ins_same)

    这是一个相当简单的归纳证明。 *)

Lemma look_ins_same: forall {A} a k (v:A) t, look a k (ins a k v t) = v.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (look_ins_other)

    这同样需要归纳。 *)

Lemma look_ins_other: forall {A} a j k (v:A) t,
   j <> k -> look a j (ins a k v t) = look a j t.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** [positive] 与 [nat] 之间的双射 *)

(** 为了将正整数上的 [lookup] 与自然数上的 [total_map] 联系起来，在 [positive]
   和 [nat] 之间建立一个【双射|Bijection】会很有帮助。我们将 [1%positive] 对应到
   [0%nat]，将 [2%positive] 对应到 [1%nat]，依此类推。 *)

Definition nat2pos (n: nat) : positive := Pos.of_succ_nat n.
Definition pos2nat (n: positive) : nat := pred (Pos.to_nat n).

Lemma pos2nat2pos: forall p, nat2pos (pos2nat p) = p.
Proof. (* 你无需阅读此证明！ *)
intro. unfold nat2pos, pos2nat.
rewrite <- (Pos2Nat.id p) at 2.
destruct (Pos.to_nat p) eqn:?.
pose proof (Pos2Nat.is_pos p). lia.
rewrite <- Pos.of_nat_succ.
reflexivity.
Qed.

Lemma nat2pos2nat: forall i, pos2nat (nat2pos i) = i.
Proof. (* 你无需阅读此证明！ *)
intro. unfold nat2pos, pos2nat.
rewrite SuccNat2Pos.id_succ.
reflexivity.
Qed.

(** 现在，利用这两个引理来证明它确实是一个双射！ *)

(** **** 练习： 2 stars，标准 (pos2nat_bijective) *)
Lemma pos2nat_injective: forall p q, pos2nat p = pos2nat q -> p=q.
(* 在这里填写 *) Admitted.

Lemma nat2pos_injective: forall i j, nat2pos i = nat2pos j -> i=j.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 证明前缀树是一种「表」ADT *)

(** 表示不变式。在什么条件下前缀树是良构的？一开始请先填入你能想到的最简单的
    条件，之后再按需修正。 *)

Definition is_trie {A: Type} (t: trie_table A) : Prop
(* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 抽象关系。这就是我们所说的「所得即所取」。也就是说，[trie_table] 的抽象
    就是通过运行 [lookup] 函数所得到的从自然数到 [A] 值的全函数。基于这个抽象
    关系，证明 [lookup_relate] 将轻而易举，但 [insert_relate] 则【并非】易事。 *)

Definition abstract {A: Type} (t: trie_table A) (n: nat) : A :=
  lookup (nat2pos n) t.

Definition Abs {A: Type} (t: trie_table A) (m: total_map A) :=
  abstract t = m.

(** **** 练习： 2 stars，标准 (is_trie)

    若你选择了【非常简单】的表示不变式，这些证明应该很容易。之后，若为了使
    [_relate] 系列证明通过而需要修改表示不变式，你也需要相应修正这些证明。 *)

Theorem empty_is_trie: forall {A} (default: A), is_trie (empty default).
(* 在这里填写 *) Admitted.

Theorem insert_is_trie: forall {A} i x (t: trie_table A),
   is_trie t -> is_trie (insert i x t).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (empty_relate)

    只需展开若干定义，使用 [extensionality]，并应用你在上面
    「关于 [lookup] 与 [insert] 之间关系的引理」一节中证明过的某条引理即可。 *)

Theorem empty_relate: forall {A} (default: A),
    Abs (empty default) (t_empty default).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (lookup_relate)

    在我们选定的抽象关系下，这条证明应该非常简单。 *)

Theorem lookup_relate: forall {A} i (t: trie_table A) m,
    is_trie t -> Abs t m -> lookup i t = m (pos2nat i).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (insert_relate)

    在我们选定的抽象关系下，这条证明并【不】简单。不过，你已经通过引理
   [look_ins_same] 和 [look_ins_other] 完成了最繁重的工作。此处无需使用归纳，
   只需展开若干定义、使用外延性，然后对 [pos2nat k =? pos2nat j] 进行分类讨论。
   要处理该分类讨论，请使用 [bdestruct]。你可能还会用到 [pos2nat_injective]。 *)

Theorem insert_relate: forall {A} k (v: A) t cts,
    is_trie t ->
    Abs t cts ->
    Abs (insert k v t) (t_update cts (pos2nat k) v).
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 合理性检查 *)

Example Abs_three_ten:
    Abs
       (insert 3 true (insert 10 true (empty false)))
       (t_update (t_update (t_empty false) (pos2nat 10) true) (pos2nat 3) true).
Proof.
try (apply insert_relate; [hnf; auto | ]).
try (apply insert_relate; [hnf; auto | ]).
try (apply empty_relate).
(* 定义好 [is_trie] 并使其正常工作后，将此处改为 Qed。 *)
(* 在这里填写 *) Admitted.

(* ################################################################# *)
(** * 总结

    以（正）整数为键的高效函数式映射，是函数式编程中最重要的数据结构之一。它们被
   广泛用于编译器和静态分析器中的符号表、有向图的表示（从节点 ID 到边列表的映射），
   以及（一般而言）任何指令式算法使用数组或【需要】可变指针的场合。

  因此，正整数上的这类【前缀树】在 Coq 编程中至关重要。它们由 Xavier Leroy 和
  Sandrine Blazy 在 CompCert 编译器（2006）中引入，如今已作为 [PositiveMap]
  模块收录于 Coq 标准库中，实现了 [FMaps] 接口。[PositiveMap] 的核心实现与本章
  展示的完全一致，只不过 [FMaps] 为 [insert] 和 [lookup] 函数使用了不同的名称，
  并额外提供了若干其他映射操作。 *)

(* 2026-12-11 18:07 *)
