(** * Color: 图着色 *)

(** 必读材料：
  Andrew W. Appel 著，
  Kempe's graph-coloring algorithm，2016 年。

  推荐阅读：
  Sandrine Blazy、Benoit Robillard 与 Andrew W. Appel 合著，
  Formal Verification of Coalescing Graph-Coloring Register Allocation，
  ESOP 2010：第 19 届欧洲程序设计研讨会，第 145-164 页，2010 年 3 月。

  对【无向图|Undirected Graph】【着色|Coloring】，是指为每个节点分配一种颜色，
  使任意两个由边直接相连的节点拥有不同颜色。图的【色数|Chromatic Number】
  是指为该图着色所需的最少颜色数。【图着色|Graph Coloring】问题是
  【NP 完全|NP-Complete】的，因此不存在多项式时间算法；但在编译器中的
  【寄存器分配|Register Allocation】等应用里，我们仍必须求解它。因此，
  人们常采用不完备算法：有些仅适用于特定类别的图，有些则只为【大多数】而非
  全部节点着色。对于许多重要应用而言，这类算法往往已经足够好用。

  本章将研究用于对图进行 K 着色的 Kempe 算法。该算法由 Alfred Kempe 于
  1879 年提出，最初旨在证明【四色定理|Four-Color Theorem】（即每个
  【平面图|Planar Graph】都可 4 着色）。他的四色证明存在漏洞，但其算法
  依然颇具价值：1976 年四色定理的成功证明正用到了它的一个（重要）变体；
  1979 年，Gregory Chaitin 将 Kempe 算法改造并应用于寄存器分配。本章将
  要证明的正是这一 Kempe-Chaitin 算法。

  我们将实现一个对无向图进行 K 着色的程序，它允许部分节点保持未着色状态。
  在寄存器分配问题中，图的节点对应程序中的变量，颜色对应寄存器，图的边则是
  【冲突约束|Interference Constraint】：由边相连的两个节点不能分配相同颜色。
  未着色的节点被称为「溢出」（spilled），即寄存器分配器会将这些节点存放在内存
  位置而非寄存器中。我们希望未着色节点越少越好，但这一愿望不会写入形式化规约。

  本节练习展示的是一个简单朴素的算法；上文引用的 Blazy 等人所描述的程序在
  多方面更为精巧，例如利用「【寄存器合并|Register Coalescing】」获得更好的
  着色结果，以及借助【工作表|Worklist】提升运行速度。

  不过，我们的算法至少采用了高效的数据结构来表示无向图、【邻接集|Adjacency Set】
  等对象。 *)

(* ################################################################# *)
(** * 预备知识：表示图 *)

(** 在 [Trie] 一章中，我们学习了如何高效表示以 Coq 中的 [positive] 数为键
    的映射（查找表）。这些前缀树在 Coq 标准库中以 [FMaps]（函数式映射）的形式
    实现，本章将直接从标准库中调用它们。[FMaps] 表示【偏函数|Partial Function】，
    即将键映射到任意类型 [t] 上的 [option(t)]。

    我们还将用到 [FSets]，即高效的键集合；你可以将其【看作】从键到 [unit] 的
    FMap，其中 [None] 表示不存在，[Some tt] 表示存在，只是其底层实现更高效一些。 *)

From Stdlib Require Import List.
From Stdlib Require Import Setoid.  (* 广义改写 *)
From Stdlib Require Import FSets.   (* 高效函数式集合 *)
From Stdlib Require Import FMaps.   (* 高效函数式映射 *)
From Stdlib Require Import PArith.  (* 正整数 *)
From VFA Require Import Perm.   (* 用于使用 <? 记法与 [bdestruct] 策略 *)

(** 图中的节点将用正整数命名。[FSets] 与 [FMaps] 分别是某元素类型上集合与映射
    的接口。其中一个实例以 [positive] 作为元素类型，并配有一个便于在前缀树中查找
    的特定比较运算符。Coq 中对应此元素类型（及其【全序|Total Order】）的模块为
    [PositiveOrderedTypeBits]。我们将用 [E] 作为该模块名的缩写。 *)

Module E := PositiveOrderedTypeBits.
Print Module E.
Print E.t.

(** [Module Type FSetInterface.S] 给出了「函数式集合」的 API。它的一个实例
    [PositiveSet] 以正整数为键。我们将其简记为 [Module S]。 *)

Module S <: FSetInterface.S := PositiveSet.
Print Module S.
Print S.elt.

(** 正整数上的函数式映射也与之类似 *)

Module M <: FMapInterface.S := PositiveMap.
Print Module M.
Print M.E.

(* ################################################################# *)
(** * 关于集合与映射的引理 *)

(** 为了对图着色算法进行推理，我们需要证明诸如此类的引理：「若从有限映射中移除一个
    元素（一条定义域到值域的绑定），所得新有限映射的定义域将包含更少的元素。」
    （显而易见！）但要证明这一点，我们需要先构建一些定义与引理。首先导入几个模块，
    它们已经证明了 FMap 的一些常用性质。 *)

Module WF := WFacts_fun E M.  (* 关于映射的实用引理库 *)
Module WP := WProperties_fun E M.  (* 更多关于映射的实用性质 *)
Print Module WF.
Print Module WP.

Check E.lt. (*   : positive -> positive -> Prop *)

(** [E.lt] 是 [positive] 数上的一个比较谓词。它【并非】通常意义下的小于运算符，
    而是另一种更契合正整数前缀树键排列方式的序关系。在应用某些关于映射与集合的引理
    时，我们需要用到以下事实：[E.lt] 是一个 [StrictOrder]（【严格序|Strict Order】，
    即【反自反|Irreflexive】且传递的），并且保持相等关系上的合同（对
    [eq ==> eq ==> iff] 是 [Proper] 的）。如下所示，我们只需从 [M] 的子模块的
    子模块的子模块中把这些事实提取出来即可。 *)

Lemma lt_strict: StrictOrder E.lt.
Proof. exact M.ME.MO.IsTO.lt_strorder. Qed.

Lemma lt_proper: Proper (eq ==> eq ==> iff) E.lt.
Proof. exact M.ME.MO.IsTO.lt_compat. Qed.

(** 映射的【定义域|Domain】是指所有映射到 [Some(_)] 的元素构成的集合。为计算定义域，
    我们可以使用 [FMaps] 抽象数据类型自带的操作 [M.fold]。它接受一个映射 [m]、函数 [f]
    以及初始值 [b]，计算 [f x1 y1 (f x2 y2 (f x3 y3 (... (f xn yn b)...)))]，其中
    [(xi,yi)] 是 [m] 中的各个元素，即对每个 [i] 都有 [M.find xi m = Some yi]。

    因此，只需选用一个将 [xi] 加入集合的函数 [f]，对所有节点执行该折叠操作，即可将
    [m] 中的全部键加入空集 [S.empty]，从而求得定义域。 *)

Definition Mdomain {A} (m: M.t A) : S.t :=
   M.fold (fun n _ s => S.add n s) m S.empty.

(** 示例：构造一个从【节点】（以 [positive] 表示）到【节点集合】（以 [S.t] 表示）的
    映射，其中节点 [3,9,2] 各自映射到空集，其余节点均无映射。 *)

Definition example_map : M.t S.t :=
(M.add 3%positive S.empty
  (M.add 9%positive S.empty
   (M.add 2%positive S.empty (M.empty S.t   )))).

Example domain_example_map:
    S.elements (Mdomain example_map) = [2;9;3]%positive.
Proof. compute. reflexivity. Qed.

(* ================================================================= *)
(** ** equivlistA *)

Print equivlistA. (*
   fun {A : Type} (eqA : A -> A -> Prop) (l l' : list A) =>
            forall x : A, InA eqA x l <-> InA eqA x l'
   : forall {A:Type}, (A->A->Prop) -> list A -> list A -> Prop *)

(** 假定两个列表 [al,bl] 包含相同的元素，顺序未必一致，即
    [forall x:A, In x al <-> In x bl]。实际上从该定义可以看出，某些元素在 [al] 与
    [bl] 中的重复次数甚至可能不同。此时我们称这两个列表「等价」。

    我们可以将其进一步推广。不再使用表示值 [x] 位于列表 [al] 中的 [In x al]，
    而是改用类型 [A] 上的另一个等价关系。于是 [InA eqA x al] 表示 [al] 中存在某个
    元素在等价关系 [eqA] 下与 [x]【等价】。例如： *)

Definition same_mod_10 (i j: nat) := i mod 10 = j mod 10.
Example InA_example:  InA same_mod_10 27 [3;17;2].
Proof. right.  left. compute. reflexivity. Qed.

(** 谓词 [equivlistA eqA al bl] 表示列表 [al] 与 [bl] 在等价关系 [eqA] 下拥有
    等价的元素集合。例如： *)

Example equivlistA_example: equivlistA same_mod_10 [3; 17] [7; 3; 27].
Proof.
split; intro.
inv H. right; left. auto.
inv H1. left. apply H0.
inv H0.
inv H. right; left. apply H1.
inv H1. left. apply H0.
inv H0. right. left. apply H1.
inv H1.
Qed.

(* ================================================================= *)
(** ** SortA_equivlistA_eqlistA

    假定两个列表 [al,bl]「等价」：它们在元素上的等价关系 [eqA] 意义下包含相同的元素
    集合（顺序可能不同，重复次数也可能不同），即假定 [equivlistA eqA al bl]。

    再假定列表 [al] 按某个【严格全序|Strict Total Order】（与同一等价关系 [eqA] 相容）
    有序，且列表 [bl] 也有序。则这两个列表必然（在模 [eqA] 意义下）【相等】。

    为便于理解，不妨先假定 [eqA] 就是普通的相等关系。此时，若 [al] 与 [bl] 包含相同
    的元素集合（或许次序不同），且两者均（按【小于】而非【小于等于】）有序，则它们
    必然相等。这显而易见。

    Coq 标准库中的定理 [SortA_equivlistA_eqlistA] 所陈述的正是这一结论： *)

Check SortA_equivlistA_eqlistA.    (*
     : forall (A : Type) (eqA : A -> A -> Prop),
       Equivalence eqA ->
       forall ltA : A -> A -> Prop,
       StrictOrder ltA ->
       Proper (eqA ==> eqA ==> iff) ltA ->
       forall l l' : list A,
       Sorted ltA l ->
       Sorted ltA l' -> equivlistA eqA l l' -> eqlistA eqA l l'  *)

(** 也就是说，假定 [eqA] 是类型 [A] 上的等价关系（即自反、对称且传递），[ltA] 是
    严格序（即反自反且传递），且 [ltA] 保持该等价关系（即若 [eqA x x'] 且
    [eqA y y']，则 [ltA x y <-> ltA x' y']）。那么，若 [l]（按比较关系 [ltA]）
    有序，[l'] 也有序，且 [l,l'] 包含等价的元素集合，则 [l,l'] 在该等价关系下
    必然是相等的列表。

    为方便思考，我们用普通的相等关系作为 [eqA]。我们将围绕「节点」类型 [E.t] 构造
    集合与映射，而 [E.t] 不过就是类型 [positive]。因此，等价关系
    [E.eq: E.t -> E.t -> Prop] 与 [eq] 完全相同。 *)

Goal E.t = positive.  Proof. reflexivity. Qed.
Goal E.eq = @eq positive.  Proof. reflexivity. Qed.

(** 由此，[eqlistA E.eq al bl] 与 [al=bl] 含义相同。 *)

Lemma eqlistA_Eeq_eq: forall al bl, eqlistA E.eq al bl <-> al=bl.
Proof.
split; intro.
* induction H. reflexivity. unfold E.eq in H. subst. reflexivity.
* subst. induction bl. constructor. constructor.
   unfold E.eq. reflexivity. assumption.
Qed.

(** 于是有如下定理：若 [al] 与 [bl] 均有序且包含「相同」的元素，则它们相等： *)

Lemma SortE_equivlistE_eqlistE:
 forall al bl, Sorted E.lt al ->
                   Sorted E.lt bl ->
                   equivlistA E.eq al bl -> eqlistA E.eq al bl.
Proof.
  apply SortA_equivlistA_eqlistA; auto.
  apply lt_strict.
  apply lt_proper.
Qed.

(** 若列表 [l] 有序，再用 [List.filter] 滤除使 [f] 返回 [false] 的元素，所得结果
    依然有序。这同样显而易见。 *)

Lemma filter_sortE: forall f l,
     Sorted E.lt l -> Sorted E.lt (List.filter f l).
Proof.
  apply filter_sort with E.eq; auto.
  apply lt_strict.
  apply lt_proper.
Qed.

(* ================================================================= *)
(** ** S.remove 与 S.elements

    [FSets] 接口（因而也包括我们的 [Module S]）提供了如下两个函数： *)

Check S.remove.  (* : S.elt -> S.t -> S.t *)
Check S.elements. (* : S.t -> list S.elt *)

(** 在模块 [S] 中自然有 [S.elt=positive]，因为这些集合的元素都是正整数。

    下面这条关于 [S.remove] 与 [S.elements] 的关系很快就会派上用场： *)

Lemma Sremove_elements:  forall (i: E.t) (s: S.t),
  S.In i s ->
     S.elements (S.remove i s) =
         List.filter (fun x => if E.eq_dec x i then false else true) (S.elements s).
Abort.  (* 在证明该引理之前，需要先做一些准备工作。 *)

(** 也就是说，若 [i] 在集合 [s] 中，则 [S.remove i s] 的元素列表就是从
    [S.elements s] 中滤除 [i] 后得到的列表。请动手证明它！ *)

(** **** 练习： 3 stars，标准 (Sremove_elements) *)
Lemma Proper_eq_eq:
  forall f, Proper (E.eq ==> @eq bool) f.
Proof.
unfold Proper. unfold respectful.
(* 在这里填写 *) Admitted.

Lemma Sremove_elements:  forall (i: E.t) (s: S.t),
  S.In i s ->
     S.elements (S.remove i s) =
         List.filter (fun x => if E.eq_dec x i then false else true) (S.elements s).
Proof.
intros.
apply eqlistA_Eeq_eq.
apply SortE_equivlistE_eqlistE.
* (* 欲证此目标，可尝试 [Search S.elements] *)
(* 在这里填写 *) admit.
* (* 使用 [filter_sortE] 证明此目标 *)
(* 在这里填写 *) admit.
*
intro j.
rewrite filter_InA; [ | apply Proper_eq_eq].
destruct (E.eq_dec j i).
(* 欲证此目标，你将需要 S.remove_1、S.remove_2、S.remove_3、
    S.elements_1 与 S.elements_2。 *)
 + (* j=i *)
(* 在这里填写 *) admit.
 + (* j <> i *)
(* 在这里填写 *) admit.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 键值对列表 *)

(** 从正整数到类型 A 的有限映射的元素列表（即 [M.t A] 的 [M.elements]）是一个由
    二元组 [(positive*A)] 组成的列表。 *)

Check M.elements. (*  : forall A : Type, M.t A -> list (positive * A) *)

(** 先从一条关于二元组列表的小引理开始：假定 [l: list (positive*A)]，则 [j] 在
    [map fst l] 中，当且仅当存在某个 [e] 使得 [(j,e)] 在 [l] 中。 *)

(** **** 练习： 2 stars，标准 (InA_map_fst_key) *)
Lemma InA_map_fst_key:
 forall A j l,
 InA E.eq j (map (@fst M.E.t A) l) <-> exists e, InA (@M.eq_key_elt A) (j,e) l.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (Sorted_lt_key)

    函数 [M.lt_key] 用于比较 [M.elements] 列表中的两个元素（即类型为 [positive*A]
    的两个二元组），它仅用 [E.lt] 比较它们的第一个分量。因此，元素列表（类型为
    [list(positive*A)]）按 [M.lt_key] 有序，当且仅当其第一分量构成的列表按 [E.lt]
    有序。 *)

Lemma Sorted_lt_key:
  forall A (al: list (positive*A)),
   Sorted (@M.lt_key A) al <->  Sorted E.lt (map (@fst positive A) al).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 基数 *)

(** 集合的【基数|Cardinality】是指其中不同元素的个数。有限映射的基数本质上就是其
    定义域集合的基数。 *)

(** **** 练习： 4 stars，标准 (cardinal_map) *)
Lemma cardinal_map:  forall A B (f: A -> B) g,
     M.cardinal (M.map f g) = M.cardinal g.

(** 提示：我在证明此定理时用到了以下引理，你也可以另辟蹊径。 *)

Check M.cardinal_1.
Check M.elements_1.
Check M.elements_2.
Check M.elements_3.
Check length_map.
Check eqlistA_length.
Check SortE_equivlistE_eqlistE.
Check InA_map_fst_key.
Check WF.map_mapsto_iff.
Check Sorted_lt_key.

(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准 (Sremove_cardinal_less) *)
Lemma Sremove_cardinal_less: forall i s,
        S.In i s ->    S.cardinal (S.remove i s) < S.cardinal s.
Proof.
intros.
repeat rewrite S.cardinal_1.
generalize (Sremove_elements _ _ H); intro.
rewrite H0; clear H0.
(* 在这里填写 *) Admitted.
(** [] *)

(** 我们已有引理 [SortA_equivlistA_eqlistA]，它适用于任意等价关系与任意全序关系
    （只要两者相容）。下面将其特化到特定的等价关系（[M.eq_key_elt]）与序关系
    （[M.lt_key]）上。 *)

Lemma specialize_SortA_equivlistA_eqlistA:
  forall A al bl,
  Sorted (@M.lt_key A) al ->
  Sorted (@M.lt_key A) bl ->
  equivlistA (@M.eq_key_elt A) al bl ->
  eqlistA (@M.eq_key_elt A) al bl.
Proof.
intros.
apply SortA_equivlistA_eqlistA with (@M.lt_key A); auto.
apply M.eqke_equiv.
apply M.ltk_strorder.
clear.
repeat intro.
unfold M.lt_key, M.eq_key_elt in *.
destruct H, H0. rewrite H,H0. split; auto.
Qed.

Lemma Proper_eq_key_elt:
 forall A,
   Proper (@M.eq_key_elt A ==> @M.eq_key_elt A ==> iff)
                (fun x y : E.t * A => E.lt (fst x) (fst y)).
Proof.
 repeat intro. destruct H,H0. rewrite H,H0. split; auto.
Qed.

(** **** 练习： 4 stars，标准 (Mremove_elements) *)
Lemma Mremove_elements:  forall A i s,
  M.In i s ->
     eqlistA (@M.eq_key_elt A) (M.elements (M.remove i s))
              (List.filter (fun x => if E.eq_dec (fst x) i then false else true) (M.elements s)).

(* 提示： *)
Check specialize_SortA_equivlistA_eqlistA.
Check M.elements_1.
Check M.elements_2.
Check M.elements_3.
Check M.remove_1.
Check M.eqke_equiv.
Check M.ltk_strorder.
Check Proper_eq_key_elt.
Check filter_InA.

(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (Mremove_cardinal_less) *)
Lemma Mremove_cardinal_less: forall A i (s: M.t A), M.In i s ->
        M.cardinal (M.remove i s) < M.cardinal s.

(** 若你已成功证出 [Sremove_cardinal_less]，不妨参考其证明来构思此题。 *)

(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (two_little_lemmas) *)

Lemma fold_right_rev_left:
  forall (A B: Type) (f: A -> B -> A) (l: list B) (i: A),
  fold_left f l i = fold_right (fun x y => f y x) i (rev l).
(* 在这里填写 *) Admitted.

Lemma Snot_in_empty: forall n, ~ S.In n S.empty.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (Sin_domain) *)
Lemma Sin_domain: forall A n (g: M.t A), S.In n (Mdomain g) <-> M.In n g.

(** 要对 [Mdomain] 定义中用到的 [M.fold] 进行推理，一条很有用的定理是
    [WP.fold_rec_bis]。 *)

(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 图着色程序由此开始 *)

Definition node := E.t.
Definition nodeset := S.t.
Definition nodemap: Type -> Type := M.t.
Definition graph := nodemap nodeset.

Definition adj (g: graph) (i: node) : nodeset :=
  match M.find i g with Some a => a | None => S.empty end.

Definition undirected (g: graph) :=
   forall i j, S.In j (adj g i) -> S.In i (adj g j).

Definition no_selfloop (g: graph) := forall i, ~ S.In i (adj g i).

Definition nodes (g: graph) := Mdomain g.

Definition subset_nodes
                    (P: node -> nodeset -> bool)
                    (g: graph) :=
   M.fold (fun n adj s => if P n adj then S.add n s else s) g S.empty.

(** 若某节点邻接集的基数小于 [K]，则称该节点具有「低度数」 *)

Definition low_deg (K: nat) (n: node) (adj: nodeset) : bool := S.cardinal adj <? K.

Definition remove_node (n: node) (g: graph) : graph :=
  M.map (S.remove n) (M.remove n g).

(* ================================================================= *)
(** ** 支撑停机性的若干证明

    在实际定义 [Function] 之前，我们需要先证明一些与算法停机性相关的引理。 *)

(** **** 练习： 3 stars，标准 (subset_nodes_sub) *)
Lemma subset_nodes_sub:  forall P g, S.Subset (subset_nodes P g) (nodes g).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (select_terminates) *)
Lemma select_terminates:
  forall (K: nat) (g : graph) (n : S.elt),
   S.choose (subset_nodes (low_deg K) g) = Some n ->
   M.cardinal (remove_node n g) < M.cardinal g.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 算法的其余部分 *)
From Stdlib Require Import Recdef.  (* 必须导入此模块方可使用 [Function] 特性 *)

Function select (K: nat) (g: graph) {measure M.cardinal g}: list node :=
  match S.choose (subset_nodes (low_deg K) g) with
  | Some n => n :: select K (remove_node n g)
  | None => nil
  end.
Proof. apply select_terminates.
Defined.  (* 切勿对 Function 使用 Qed，否则无法执行 Compute！ *)

Definition coloring := M.t node.

Definition colors_of (f: coloring) (s: S.t) : S.t :=
   S.fold (fun n s => match M.find n f with Some c => S.add c s | None => s end) s S.empty.

Definition color1 (palette: S.t) (g: graph) (n: node) (f: coloring) : coloring :=
   match S.choose (S.diff palette (colors_of f (adj g n))) with
   | Some c => M.add n c f
   | None => f
   end.

Definition color (palette: S.t) (g: graph) : coloring :=
  fold_right (color1 palette g)  (M.empty _) (select (S.cardinal palette) g).

(* ################################################################# *)
(** * 算法正确性证明 *)

(** 我们希望证明 [color] 函数生成的任何着色结果都确实满足冲突约束。这一性质称为
    [coloring_ok]。 *)

Definition coloring_ok (palette: S.t) (g: graph) (f: coloring) :=
 forall i j, S.In j (adj g i) ->
     (forall ci, M.find i f = Some ci -> S.In ci palette) /\
     (forall ci cj, M.find i f = Some ci -> M.find j f = Some cj -> ci<>cj).

(** **** 练习： 2 stars，标准 (adj_ext) *)
Lemma adj_ext: forall g i j, E.eq i j -> S.eq (adj g i) (adj g j).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (in_colors_of_1) *)
Lemma in_colors_of_1:
  forall i s f c, S.In i s -> M.find i f = Some c -> S.In c (colors_of f s).
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准 (color_correct) *)
Theorem color_correct:
  forall palette g,
       no_selfloop g ->
       undirected g ->
       coloring_ok palette g (color palette g).
(* 在这里填写 *) Admitted.
(** [] *)

(** 至此，算法正确性的证明全部完成。 *)

(* ################################################################# *)
(** * 在实际测试用例上试用算法 *)

Local Open Scope positive.
(* 现在 1、2、3 等都是 [positive] 数的记法。 *)
(* 我们只使用三种颜色 *)
Definition palette: S.t := fold_right S.add S.empty [1; 2; 3].

Definition add_edge (e: (E.t*E.t)) (g: graph) : graph :=
 M.add (fst e) (S.add (snd e) (adj g (fst e)))
  (M.add (snd e) (S.add (fst e) (adj g (snd e))) g).

Definition mk_graph (el: list (E.t*E.t)) :=
  fold_right add_edge (M.empty _) el.

Definition G :=
    mk_graph [ (5,6); (6,2); (5,2); (1,5); (1,2); (2,4); (1,4)].

Compute (S.elements (Mdomain G)). (* = [4; 2; 6; 1; 5] *)

Compute (M.elements (color palette G)). (* = [(4, 1); (2, 3); (6, 2); (1, 2); (5, 1)] *)

(** 这就是我们的图着色结果：节点 [4] 着以颜色 [1]，节点 [2] 着以颜色 [3]，
    节点 [6] 与 [1] 着以颜色 [2]，节点 [5] 着以颜色 [1]。 *)


(* 2026-12-11 18:07 *)
