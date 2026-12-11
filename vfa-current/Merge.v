(** * Merge: 归并排序：规约与正确性证明 *)

From VFA Require Import Perm.
From VFA Require Import Sort.
From Stdlib Require Import Recdef.  (* 使用 [Function] 特性所需 *)

(** 【归并排序|Merge Sort】是一种广为人知的排序算法，通常表示为数组上的
    【指令式|Imperative】算法，其最坏情况执行时间为 O(n log n)，
    并需要 O(n) 的辅助空间。

    其基本思想十分简单：我们将待排序数据拆分为两半，递归地对每一半排序，
    然后将两半的（有序）结果归并在一起：

    [[
    mergesort xs =
      split xs into ys,zs;
      ys' = mergesort ys;
      zs' = mergesort zs;
      return (merge ys' zs')
    ]]

    （与往常一样，若你不熟悉归并排序，请查阅维基百科或你喜爱的算法教材。）

    列表上的归并排序原理基本相同：我们先将原列表拆分为两半，递归地对每个子列表排序，
    再将两个子列表归并起来。与指令式算法相比，唯一的区别在于拆分列表需要 O(n) 而非
    O(1) 的时间；不过这并不影响渐近开销，因为归并步骤本身就需要 O(n) 的时间。
*)

(* ================================================================= *)
(** ** 拆分及其性质 *)

(** 让我们试着用 Gallina 编写归并排序的代码。第一步是编写一个拆分函数。
    实现方式有多种，只要拆分结果的长度（大致）相等，具体的拆分方式并不重要。
    例如，若已知列表长度，我们可以据此在中点处拆分。但下面有一种更具吸引力的方案，
    它只是交替地将元素分配到左、右两个子列表中：
*)

Fixpoint split {X:Type} (l:list X) : (list X * list X) :=
  match l with
  | [] => ([],[])
  | [x] => ([x],[])
  | x1::x2::l' =>
    let (l1,l2) := split l' in
    (x1::l1,x2::l2)
  end.

(** 注：为了通用性，我们将此函数定义为【多态|Polymorphic】的，
    因为列表中元素的类型与拆分过程无关。

    尽管该函数的定义很直接，但围绕它进行证明却有些棘手。
    让我们尝试证明下面这个显然成立的引理：
*)

Lemma split_len_first_try: forall {X} (l:list X) (l1 l2: list X),
    split l = (l1,l2) ->
    length l1 <= length l /\
    length l2 <= length l.
Proof.
  induction l; intros.
  - inv H. simpl. lia.
  - destruct l as [| x l'].
    + inv H.
      split; simpl; auto.
    + inv H. destruct (split l') as [l1' l2'] eqn:E. inv H1.
      (* 我们卡住了！归纳假设讨论的是 [split (x::l')]，
         但我们只知道关于 [split (a::x::l')] 的信息。 *)
Abort.

(** 这里的问题在于，列表的标准【归纳原理|Induction Principle】要求我们证明：
    若某性质对任意非空列表的表尾成立，则它对该非空列表本身也成立。
    而我们在此需要的是一个「两步」归纳原理，它改为要求我们证明：
    若某性质对某个长度至少为 2 的列表之表尾的表尾成立，则它对该列表也成立。
    形式化表述如下：
*)

Definition list_ind2_principle:=
    forall (A : Type) (P : list A -> Prop),
      P [] ->
      (forall (a:A), P [a]) ->
      (forall (a b : A) (l : list A), P l -> P (a :: b :: l)) ->
      forall l : list A, P l.

(** 若假定这一「非标准」归纳原理正确，借助允许指定所用归纳原理的
    [induction] 策略，[split_len] 的证明就很容易：
*)

Lemma split_len': list_ind2_principle ->
    forall {X} (l:list X) (l1 l2: list X),
    split l = (l1,l2) ->
    length l1 <= length l /\
    length l2 <= length l.
Proof.
  unfold list_ind2_principle; intro IP.
  induction l using IP; intros.
  - inv H. lia.
  - inv H. simpl; lia.
  - inv H. destruct (split l) as [l1' l2']. inv H1.
    simpl.
    destruct (IHl l1' l2') as [P1 P2]; auto; lia.
Qed.

(** 我们仍需证明 [list_ind2_principle]。证明方法有多种，
    其中一种直接的方式是显式写出一个【证明项|Proof Term】，如下所示： *)

Definition list_ind2 :
  forall (A : Type) (P : list A -> Prop),
      P [] ->
      (forall (a:A), P [a]) ->
      (forall (a b : A) (l : list A), P l -> P (a :: b :: l)) ->
      forall l : list A, P l :=
  fun (A : Type)
      (P : list A -> Prop)
      (H : P [])
      (H0 : forall a : A, P [a])
      (H1 : forall (a b : A) (l : list A), P l -> P (a :: b :: l))  =>
    fix IH (l : list A) :  P l :=
    match l with
    | [] => H
    | [x] => H0 x
    | x::y::l' => H1 x y l' (IH l')
    end.

(** 在此，[fix] 关键字定义了一个类型为 [forall l:list A, P l] 的局部递归函数
    [IH]，它作为 [list_ind2] 的整体值被返回。与往常一样，该函数对 Coq 而言必须显然是
    终止的（事实确实如此，因为递归调用作用于原实参 [l] 的子列表 [l'] 上），
    并且 [match] 必须穷尽所有可能的列表（这也显然满足）。
*)

(** 手握这一归纳原理，我们终于可以顺理成章地证明 [split_len]：
*)

Lemma split_len: forall {X} (l:list X) (l1 l2: list X),
    split l = (l1,l2) ->
    length l1 <= length l /\
    length l2 <= length l.
Proof.
 apply (@split_len' list_ind2).
Qed.

(** **** 练习： 3 stars，标准 (split_perm) *)

(** 下面是另一个关于 [split] 的事实，我们稍后会用到它。
*)

Lemma split_perm : forall {X:Type} (l l1 l2: list X),
    split l = (l1,l2) -> Permutation l (l1 ++ l2).
Proof.
  induction l as [| x | x1 x2 l1' IHl'] using list_ind2; intros.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 定义归并 *)

(** 接下来，我们需要一个 [merge] 函数，它接受两个有序的（自然数）列表，
    并返回它们的有序归并结果。这似乎很容易写出：

    [[
    Fixpoint merge l1 l2 :=
      match l1, l2 with
      | [], _ => l2
      | _, [] => l1
      | a1::l1', a2::l2' =>
          if a1 <=? a2 then a1 :: merge l1' l2 else a2 :: merge l1 l2'
      end.
    ]]

    但 Coq 会拒绝这个定义并给出如下报错信息：

    [[
    Error: Cannot guess decreasing argument of fix.
    ]]

    Coq 要求每个 [Fixpoint] 定义在某个指定参数上都必须是
    【结构上递归|Structurally Recursive】的，即每次递归调用传递给被调用者的值，
    都必须是调用者实参值的子项。这项检查保证了每个 [Fixpoint] 确实都会终止。

    显然该函数实际上是会终止的，因为在每次调用中，[l1] 或 [l2] 两者之一都会被
    传入其原值的表尾。但不幸的是，[Fixpoint] 的递归调用必须始终在【单一固定的】
    参数上递减，而 [l1] 和 [l2] 都不满足这一点。（这就是 Coq 无法猜出该使用哪个
    参数的原因。）我们完全有理由希望 Coq 能更聪明一些，但它并没有。

    当「自然」的 [Fixpoint] 写法行不通时，有多种方法可以说服 Coq 某个函数确实
    会终止。在此情形下，稍微发挥一点创造力（或者偷看一下 Coq 标准库），
    便能得出如下定义：
*)

Fixpoint merge l1 l2  {struct l1} :=
  let fix merge_aux l2 :=
  match l1, l2 with
  | [], _ => l2
  | _, [] => l1
  | a1::l1', a2::l2' =>
      if a1 <=? a2 then a1 :: merge l1' l2 else a2 :: merge_aux l2'
  end
  in merge_aux l2.

(** Coq 接受外层定义是因为它在 [l1] 上结构上递减（我们通过 [{struct l1}]
    注解指明了这一点，尽管即使不写 Coq 也能猜出来）；接受内层定义则是因为它在
    其（唯一的）参数上是结构上递归的。（注意 [let fix ... in ... end] 只是一种
    定义局部递归函数的机制。）

    事实证明，这个定义用起来相当顺手；唯一恼人之处在于化简时会展示出 [merge_aux]
    的定义，如下例所示。

    首先，让我们回顾一下：Coq 会将对多个参数的 [match] 脱糖为嵌套的匹配序列：
*)

Print merge.

(** ==>（为清晰起见稍作重命名后）

    [[
    fix merge (l1 l2 : list nat) {struct l1} : list nat :=
      let
        fix merge_aux (l2 : list nat) : list nat :=
          match l1 with
          | [] => l2
          | a1 :: l1' =>
              match l2 with
              | [] => l1
              | a2 :: l2' =>
                  if a1 <=? a2 then a1 :: merge l1' l2 else a2 :: merge_aux l2'
              end
          end in
      merge_aux l2.
    ]]
*)

(** 下面我们来证明关于 [merge] 的几个简单引理：
*)

Lemma merge2 : forall (x1 x2:nat) r1 r2,
    x1 <= x2 ->
    merge (x1::r1) (x2::r2) =
    x1::merge r1 (x2::r2).
Proof.
  intros.
  simpl. (* 这一步以不太令人愉快的方式展开了，但我们仍能看懂它。
      观察 [(fix merge_aux ...)] 这一项：它表示局部函数 [merge_aux]
      在自由变量 [l1] 被替换为 [x1::r1] 后的结果，对 [l1] 的匹配已化简为
      第二个分支（非空情况），且 [x1] 和 [r1] 已分别替换模式变量 [a1] 和 [l1']。
      整个 [fix] 被应用于 [r2]，但在得知 [r2] 的结构之前，
      Coq 不会尝试做进一步化简。 *)
  bdestruct (x1 <=? x2).
  - auto.
  - (* 由于 [H] 和 [H0] 矛盾，此情况可直接由 [lia] 得证。
       不过（暂且忽略这一点），请注意若我们为 [l2] 提供一些结构，
       就能促使进一步化简发生： *)
    simpl. (* 无效果 *)
    destruct r2; simpl.  (* 取得了一些进展 *)
    + lia.
    + lia.
Qed.

Lemma merge_nil_l : forall l, merge [] l = l.
Proof.
  intros. simpl.
  (* 我们再次看到了特化到 [l1 = nil] 时的 [merge_aux]。
     现在只剩下 [match] 表达式的第一个分支（空列表情况），它直接返回 [l2]；
     换言之，这里的 [fix] 就是恒等函数。同样地，该 [fix] 被应用于 [l]。
     令人恼火的是，除非先对 [l] 进行解构，否则 Coq 【仍然】拒绝执行此次应用
     （即便结果总是 [l]）。 *)
  destruct l.
  - auto.
  - auto.
Qed.

(** 启示：

    (1) 尽管涉及局部递归函数的证明状态可能难以阅读，但请坚持下去！

    (2) 若 Coq 不愿化简某个「显而易见」的函数应用，请尝试对实参进行解构。

    我们将把 [merge] 的其他性质留待稍后再陈述和证明。
*)

(* ================================================================= *)
(** ** 定义归并排序 *)

(** 最后，我们需要定义归并排序主函数本身。同样地，我们或许希望能写出如下这样
    简洁的代码：

    [[
    Fixpoint mergesort (l: list nat) :  list nat :=
       let (l1,l2) := split l in
       merge (mergesort l1) (mergesort l2).
    ]]

    由于该函数只有一个参数，Coq 会猜测它意欲在该参数上结构递减，但仍然拒绝了
    这个定义，这次报错如下：

    [[
    Recursive call to mergesort has principal argument equal to
    "l1" instead of a subterm of "l".
    ]]

    问题再次出在 Coq 无从得知 [l1] 和 [l2] 比 [l]「更小」。而这一次我们很难抱怨
    Coq 太笨，因为 [split] 返回的列表比传入列表更小这一事实并不平凡。

    实际上，这甚至是不成立的！考虑一下 [split] 在空列表或单元素列表上的行为……
    在这个例子里，Coq 对全函数的要求反而帮助我们纠正了代码定义。我们真正想写的
    其实更接近于：

    [[
    Fixpoint mergesort (l: list nat) :  list nat :=
        match l with
        | [] => []
        | [x] => [x]
        | _ => let (l1,l2) := split l in merge (mergesort l1) (mergesort l2).
    ]]

    现在这个函数确实会终止了！但 Coq 依然不允许我们用 [Fixpoint] 来编写它。
    相反，我们需要借助另一种（共有多种可选）定义函数的机制，它允许我们显式证明
    函数只在更小的实参上调用自身。我们将使用 [Function] 命令：
*)

Function mergesort (l: list nat) {measure length l} :  list nat :=
  match l with
  | [] => []
  | [x] => [x]
  | _ => let (l1,l2) := split l in
         merge (mergesort l1) (mergesort l2)
  end.

(** [Function] 与 [Fixpoint] 类似，但它允许我们为函数参数显式指定一个
    【度量|Measure】。注解 [{measure length l}] 表明，将函数 [length] 应用于实参
    [l] 所得的结果用作递减度量。处理完这一定义后，Coq 会进入证明模式，要求我们证明
    每次递归调用确实都作用于更短的列表上。所幸我们此前已经证明了这一事实。
*)

Proof.
  - (* 对 l1 的递归调用 *)
    intros.
    simpl in *. destruct (split l1) as [l1' l2'] eqn:E. inv teq1. simpl.
    destruct (split_len _ _ _ E).
    lia.
  - (* 对 l2 的递归调用 *)
    intros.
    simpl in *. destruct (split l1) as [l1' l2'] eqn:E. inv teq1. simpl.
    destruct (split_len _ _ _ E).
    lia.
Defined.

(** 注意，此处的 [Proof] 必须以关键字 [Defined] 而非 [Qed] 结尾；若不这样做，
    我们就无法用 [mergesort] 进行实际计算。

    使用 [Function] 而非 [Fixpoint] 定义 [mergesort]，会自动生成一些后续使用
    它时会用到的辅助定义。首先，我们得到一个引理 [mergesort_equation]，它能对该
    函数执行单层展开。 *)

Check mergesort_equation.

(** ==>

    [[
    mergesort_equation
     : forall l : list nat,
       mergesort l =
       match l with
       | [] => []
       | [x] => [x]
       | x :: _ :: _ =>
           let (l2, l3) := split l in merge (mergesort l2) (mergesort l3)
       end
    ]]

    我们应当始终使用 [apply mergesort_equation] 来化简对 [mergesort] 的调用，
    而非尝试对其使用 [unfold] 或 [simpl]，后者会导致丑陋或令人费解的结果。

    其次，我们还会得到一个归纳原理 [mergesort_ind]；使用该原理进行归纳，
    往往比直接对实参 [l] 使用列表归纳容易得多。
*)

Check mergesort_ind.

(** ==>
    [[
    mergesort_ind
     : forall P : list nat -> list nat -> Prop,
       (forall l : list nat, l = [] -> P [] []) ->
       (forall (l : list nat) (x : nat), l = [x] -> P [x] [x]) ->
       (forall l _x : list nat,
        l = _x ->
        match _x with
        | _ :: _ :: _ => True
        | _ => False
        end ->
        forall l1 l2 : list nat,
        split l = (l1, l2) ->
        P l1 (mergesort l1) ->
        P l2 (mergesort l2) -> P _x (merge (mergesort l1) (mergesort l2))) ->
        forall l : list nat, P l (mergesort l)
    ]]
*)

(* ================================================================= *)
(** ** 正确性：有序性 *)

(** 与插入排序一样，我们的目标是证明归并排序生成的有序列表是原列表的
    【排列|Permutation】，即证明：

    [[
    is_a_sorting_algorithm mergesort
    ]]

    我们将先证明 [mergesort] 会生成有序列表。其中的关键引理在于证明两个有序列表
    经 [merge] 归并后仍是有序列表。先拆出一个子引理或许最为简便：
*)

(** **** 练习： 2 stars，标准 (sorted_merge1) *)
Lemma sorted_merge1 : forall x x1 l1 x2 l2,
    x <= x1 -> x <= x2 ->
    sorted (merge (x1::l1) (x2::l2)) ->
    sorted (x :: merge (x1::l1) (x2::l2)).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准 (sorted_merge) *)
Lemma sorted_merge : forall l1, sorted l1 ->
                     forall l2, sorted l2 ->
                     sorted (merge l1 l2).
Proof.
  (* 提示：这是一个不寻常的情况，对 [l1] 做归纳比对 [sorted l1] 做归纳
     要【容易得多】。你还需要对 [l2] 做嵌套归纳。 *)
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (mergesort_sorts) *)
Lemma mergesort_sorts: forall l, sorted (mergesort l).
Proof.
  apply mergesort_ind; intros. (* 注意我们使用了专门的归纳原理。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 正确性：排列 *)

(** 最后，我们必须证明 [mergesort] 返回其输入的一个排列。

    与往常一样，关键引理在于 [merge]。

    顺带一提，若你觉得更方便，完全可以导入 [Multiset] 或 [BagPerm]
    中以【多重集|Multiset】形式给出的排列替代刻画，并用它代替 [Permutation]。
    （我也不确定那样是否更容易！）
*)

(** **** 练习： 3 stars，高级 (merge_perm) *)
Lemma merge_perm: forall (l1 l2: list nat),
    Permutation (l1 ++ l2) (merge l1 l2).
Proof.
  (* 提示：需要对 [l2] 做嵌套归纳。 *)
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (mergesort_perm) *)
Lemma mergesort_perm: forall l, Permutation l (mergesort l).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 汇总如下： *)

Theorem mergesort_correct:
  is_a_sorting_algorithm mergesort.
Proof.
  split.
  apply mergesort_perm.
  apply mergesort_sorts.
Qed.

(** $Date$ *)

(* 2026-12-11 18:07 *)
