(** * Binom: 二项队列 *)

(** 本章使用【二项队列|Binomial Queue】实现快速可合并【优先队列|Priority Queue】，
    并证明其正确性。

    [empty] 操作为常数时间，[insert]、[delete_max] 与 [merge] 操作均为 logN 时间。
    （不过 [nat] 上的比较需要线性时间。可参阅 [Extract] 一章了解如何解决此问题。） *)

(* ################################################################# *)
(** * 必读材料
  《Binomial Queues》{https://www.cs.princeton.edu/~appel/Binom.pdf}，
  Andrew W. Appel 著，2016 年。

  《Binomial Queues》{https://www.cs.princeton.edu/~appel/BQ.pdf}，
  摘自 Robert Sedgewick 著【《Java 算法（第 3 版，第 1-4 部分）：基础、数据结构、排序与搜索》】
  第 9.7 节，Addison-Wesley 出版，2002 年。
*)

(* ################################################################# *)
(** * 程序实现 *)

From Stdlib Require Import Strings.String. (* 用于人工评分 *)
From VFA Require Import Perm.
From VFA Require Import Priqueue.

Module BinomQueue <: PRIQUEUE.

Definition key := nat.

Inductive tree : Type :=
|  Node: key -> tree -> tree -> tree
|  Leaf : tree.

(** 使用二项队列数据结构实现的优先队列是一个树列表。列表的第 [i] 个元素
    要么是 [Leaf]，要么是恰好包含 [2^i] 个节点的【2 的幂堆|Power-of-2 Heap】。

    若你已读过 Sedgewick 的材料，这份程序会很清晰；否则可能会显得有些晦涩。
*)

Definition priqueue := list tree.

Definition empty : priqueue := nil.

Definition smash (t u:  tree) : tree :=
  match t , u with
  |  Node x t1 Leaf, Node y u1 Leaf =>
                   if  x >? y then Node x (Node y u1 t1) Leaf
                                else Node y (Node x t1 u1) Leaf
  | _ , _ => Leaf  (* 任意无效树 *)
  end.

Fixpoint carry (q: list tree) (t: tree) : list tree :=
  match q, t with
  | nil, Leaf        => nil
  | nil, _            => t :: nil
  | Leaf :: q', _  => t :: q'
  | u :: q', Leaf  => u :: q'
  | u :: q', _       => Leaf :: carry q' (smash t u)
 end.

Definition insert (x: key) (q: priqueue) : priqueue :=
     carry q (Node x Leaf Leaf).

Eval compute in fold_left (fun x q =>insert q x) [3;1;4;1;5;9;2;3;5] empty.
(**
    = [Node 5 Leaf Leaf;
       Leaf;
       Leaf;
       Node 9
          (Node 4 (Node 3 (Node 1 Leaf Leaf) (Node 1 Leaf Leaf))
             (Node 3 (Node 2 Leaf Leaf) (Node 5 Leaf Leaf)))
          Leaf]
     : priqueue
*)

Fixpoint join (p q: priqueue) (c: tree) : priqueue :=
  match p, q, c with
    [], _ , _            => carry q c
  | _, [], _             => carry p c
  | Leaf::p', Leaf::q', _              => c :: join p' q' Leaf
  | Leaf::p', q1::q', Leaf            => q1 :: join p' q' Leaf
  | Leaf::p', q1::q', Node _ _ _  => Leaf :: join p' q' (smash c q1)
  | p1::p', Leaf::q', Leaf            => p1 :: join p' q' Leaf
  | p1::p', Leaf::q',Node _ _ _   => Leaf :: join p' q' (smash c p1)
  | p1::p', q1::q', _                   => c :: join p' q' (smash p1 q1)
 end.

Fixpoint unzip (t: tree) (cont: priqueue -> priqueue) : priqueue :=
  match t with
  |  Node x t1 t2   => unzip t2 (fun q => Node x t1 Leaf  :: cont q)
  | Leaf => cont nil
  end.

Definition heap_delete_max (t: tree) : priqueue :=
  match t with
    Node x t1 Leaf  => unzip t1 (fun u => u)
  | _ => nil   (* 针对非良构树或空树的无效值 *)
  end.

Fixpoint find_max' (current: key) (q: priqueue) : key :=
  match q with
  |  []         => current
  | Leaf::q' => find_max' current q'
  | Node x _ _ :: q' => find_max' (if x >? current then x else current) q'
  end.

Fixpoint find_max (q: priqueue) : option key :=
  match q with
  | [] => None
  | Leaf::q' => find_max q'
  | Node x _ _ :: q' => Some (find_max' x q')
 end.

Fixpoint delete_max_aux (m: key) (p: priqueue) : priqueue * priqueue :=
  match p with
  | Leaf :: p'   => let (j,k) := delete_max_aux m p'  in (Leaf::j, k)
  | Node x t1 Leaf :: p' =>
       if m >? x
       then (let (j,k) := delete_max_aux m p'
             in (Node x t1 Leaf::j,k))
       else (Leaf::p', heap_delete_max (Node x t1 Leaf))
  | _ => (nil, nil) (* 无效值 *)
  end.

Definition delete_max (q: priqueue) : option (key * priqueue) :=
  match find_max q with
  | None => None
  | Some  m => let (p',q') := delete_max_aux m q
                            in Some (m, join p' q' Leaf)
  end.

Definition merge (p q: priqueue) := join p q Leaf.

(* ################################################################# *)
(** * 刻画谓词 *)

(** [t] 是深度为 [n] 的【完全二叉树|Complete Binary Tree】，其中每个键均 <= [m] *)

Fixpoint pow2heap' (n: nat) (m: key) (t: tree) :=
 match n, m, t with
    0, m, Leaf       => True
  | 0, m, Node _ _ _  => False
  | S _, m,Leaf    => False
  | S n', m, Node k l r  =>
       m >= k /\ pow2heap' n' k l /\ pow2heap' n' m r
 end.

(** [t] 是深度为 [n] 的 2 的幂堆 *)

Definition pow2heap (n: nat) (t: tree) :=
  match t with
    Node m t1 Leaf => pow2heap' n m t1
  | _ => False
  end.

(** [l] 是【二项堆|Binomial Heap】的第 [i] 个表尾 *)

Fixpoint priq'  (i: nat) (l: list tree) : Prop :=
   match l with
  | t :: l' => (t=Leaf \/ pow2heap i t) /\ priq' (S i) l'
  | nil => True
 end.

(** [q] 是一个二项堆 *)

Definition priq (q: priqueue) : Prop := priq' 0 q.

(* ################################################################# *)
(** * 算法正确性证明 *)

(* ================================================================= *)
(** ** 各函数保持表示不变式 *)

(** ……即 [priq] 性质，或与之密切相关的 [pow2heap] 性质。
*)

(** **** 练习： 1 star，标准 (empty_priq)  *)
Theorem empty_priq: priq empty.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (smash_valid) *)
Theorem smash_valid:
       forall n t u, pow2heap n t -> pow2heap n u -> pow2heap (S n) (smash t u).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (carry_valid) *)
Theorem carry_valid:
           forall n q,  priq' n q ->
           forall t, (t=Leaf \/ pow2heap n t) -> priq' n (carry q t).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (insert_valid) *)
Theorem insert_priq: forall x q, priq q -> priq (insert x q).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (join_valid) *)
(* 此证明较长，但每一步都相当直接。只需在最开头执行一次 [induction]。 *)
Theorem join_valid: forall p q c n, priq' n p -> priq' n q -> (c=Leaf \/ pow2heap n c) -> priq' n (join p q c).
(* 在这里填写 *) Admitted.
(** [] *)

Theorem merge_priq:  forall p q, priq p -> priq q -> priq (merge p q).
Proof.
 intros. unfold merge. apply join_valid; auto.
Qed.

(** **** 练习： 5 stars，标准，可选 (delete_max_Some_priq) *)
Theorem delete_max_Some_priq:
      forall p q k, priq p -> delete_max p = Some(k,q) -> priq q.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 抽象关系 *)

(** [tree_elems t l] 表示 t 中的键与 l 中的元素相同（计入重复元素） *)

Inductive tree_elems: tree -> list key -> Prop :=
| tree_elems_leaf: tree_elems Leaf nil
| tree_elems_node:  forall bl br v tl tr b,
           tree_elems tl bl ->
           tree_elems tr br ->
           Permutation b (v::bl++br) ->
           tree_elems (Node v tl tr) b.

(** **** 练习： 3 stars，标准 (priqueue_elems)

    请仿照 [tree_elems] 写一个归纳定义，将优先队列「l」与其所有元素组成的列表
    关联起来。

    从 [tree_elems] 的定义中可以看到，一棵 [tree] 关联到其键的【任意】排列，
    而非仅仅单个排列。你的 [priqueue_elems] 关系也应具有类似行为，
    并采用与 [tree_elems] 基本相同的技巧。
*)

Inductive priqueue_elems: list tree -> list key -> Prop :=
             (* 在这里填写 *)
.
(* 不要修改下面这行： *)
Definition manual_grade_for_priqueue_elems : option (nat*string) := None.
(** [] *)

Definition Abs (p: priqueue) (al: list key) := priqueue_elems p al.

(* ================================================================= *)
(** ** 抽象关系的合理性检查 *)

(** **** 练习： 2 stars，标准 (tree_elems_ext)

    tree_elems 关系的外延性定理 *)

Theorem tree_elems_ext: forall t e1 e2,
  Permutation e1 e2 -> tree_elems t e1 -> tree_elems t e2.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (tree_perm) *)
Theorem tree_perm: forall t e1 e2,
  tree_elems t e1 -> tree_elems t e2 -> Permutation e1 e2.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (priqueue_elems_ext)

    要证明 [priqueue_elems_ext]，几乎可以直接复制粘贴 [tree_elems_ext] 的证明，
    只需稍作修改即可。 *)

Theorem priqueue_elems_ext: forall q e1 e2,
  Permutation e1 e2 -> priqueue_elems q e1 -> priqueue_elems q e2.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (abs_perm) *)
Theorem abs_perm: forall p al bl,
   priq p -> Abs p al -> Abs p bl -> Permutation al bl.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (can_relate) *)
Lemma tree_can_relate: forall t, exists al, tree_elems t al.
Proof.
(* 在这里填写 *) Admitted.

Theorem can_relate:  forall p, priq p -> exists al, Abs p al.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 各函数保持抽象关系 *)
(** **** 练习： 1 star，标准 (empty_relate) *)
Theorem empty_relate:  Abs empty nil.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (smash_elems)

    警告：此证明相当长。 *)

Theorem smash_elems: forall n t u bt bu,
                     pow2heap n t -> pow2heap n u ->
                     tree_elems t bt -> tree_elems u bu ->
                     tree_elems (smash t u) (bt ++ bu).
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 选做练习 *)

(** 其中部分证明相当长，但并不算特别棘手。 *)

(** **** 练习： 4 stars，标准，可选 (carry_elems) *)
Theorem carry_elems:
      forall n q,  priq' n q ->
      forall t, (t=Leaf \/ pow2heap n t) ->
      forall eq et, priqueue_elems q eq ->
                          tree_elems t et ->
                          priqueue_elems (carry q t) (eq++et).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (insert_elems) *)
Theorem insert_relate:
        forall p al k, priq p -> Abs p al -> Abs (insert k p) (k::al).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准，可选 (join_elems) *)
Theorem join_elems:
                forall p q c n,
                      priq' n p ->
                      priq' n q ->
                      (c=Leaf \/ pow2heap n c) ->
                  forall pe qe ce,
                             priqueue_elems p pe ->
                             priqueue_elems q qe ->
                             tree_elems c ce ->
                              priqueue_elems (join p q c) (ce++pe++qe).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (merge_relate) *)
Theorem merge_relate:
    forall p q pl ql al,
       priq p -> priq q ->
       Abs p pl -> Abs q ql -> Abs (merge p q) al ->
       Permutation al (pl++ql).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 5 stars，标准，可选 (delete_max_None_relate) *)
Theorem delete_max_None_relate:
        forall p, priq p -> (Abs p nil <-> delete_max p = None).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 5 stars，标准，可选 (delete_max_Some_relate) *)
Theorem delete_max_Some_relate:
  forall (p q: priqueue) k (pl ql: list key), priq p ->
   Abs p pl ->
   delete_max p = Some (k,q) ->
   Abs q ql ->
   Permutation pl (k::ql) /\ Forall (ge k) ql.
(* 在这里填写 *) Admitted.
(** [] *)

(** 写下下面这一行，我们就大功告成了！我们已证明二项队列是可合并优先队列的
    正确实现。也就是说，我们构造出了满足 [Module Type PRIQUEUE] 的
    [Module BinomQueue]。 *)

End BinomQueue.

(* ################################################################# *)
(** * 性能测量 *)

(** **** 练习： 5 stars，标准，可选 (binom_measurement)

    仿照 [Extract] 中的风格，改造本程序（不必改造证明），使其使用 OCaml
    整数作为键。编写一个 ML 程序，用随机输入对其进行测试，并将运行时间与
    [Priqueue] 中同样改用 OCaml 整数的实现进行对比。
*)
(** [] *)

(* 2026-12-11 18:07 *)
