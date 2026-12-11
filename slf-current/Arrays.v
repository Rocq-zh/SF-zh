(** * Arrays: 数组推理 *)

Set Implicit Arguments.
From SLF Require Import LibSepReference LibSepTLCbuffer.
#[global] Hint Rewrite conseq_cons' : rew_listx.
Open Scope wp_scope.

Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.
Implicit Type p q : loc.
Implicit Type k : nat.
Implicit Type i n : int.
Implicit Type v : val.
Implicit Types z : nat.

(* ################################################################# *)
(** * 第一遍 *)

(** 本章介绍如何在【分离逻辑|Separation Logic】中为 ML 风格的数组操作编写【规约|Specification】。
    在类 ML 语言中，大小为 [n] 的数组是一个大小为 [n+1] 的已分配块，其头字段存储数组长度。
    要对数组执行 [get] 或 [set] 操作，程序员需提供指向数组对象的指针（即头单元的地址）
    以及待操作的索引。

    本章首先介绍数组的【大足迹|Large-Footprint】操作，它通过形如 [harray L p] 的
    【表示谓词|Representation Predicate】来刻画。随后我们为相同操作给出
    【小足迹|Small-Footprint】规约，其中涉及表示单个单元的表示谓词 [hcell v p i]，
    以及表示头字段的谓词 [hheader p n]。有趣的是，仅凭头单元谓词就足以读取数组长度。

    我们将通过操作数组段的递归函数 [quicksort]，展示小足迹规约在推理中的优势。
    数组段由【堆谓词|Heap Predicate】 [harray_seg L p i] 描述。
    利用数组段，我们可以对递归调用未涉及的数组部分进行「框架化」。

    本章的「更多细节」部分解释如何基于「将堆表示为从位置到值的有限映射」这一模型，
    定义谓词 [hheader]、[hcell]、[hseg] 和 [harray]。「可选内容」部分则展示如何利用
    块分配与【指针算术|Pointer Arithmetic】来实现并验证 [make]、[length]、[get] 和 [set]。 *)

(* ================================================================= *)
(** ** 数组操作的大足迹规约 *)

(** 堆谓词 [harray L p] 断言地址 [p] 处分配了一个数组，且其元素由列表 [L] 描述。
    在此阶段，我们先将该谓词公理化。 *)

Parameter harray : forall (L:list val) (p:loc), hprop.

(** 原始操作 [val_array_make n v] 分配一个长度为 [n] 的新数组，每个单元均存放值 [v]。 *)

Parameter val_array_make : val.

(** [val_array_make] 的规约要求长度 [n] 非负。输出数组被描述为由 [n] 个 [v] 组成的列表，
    该列表由辅助函数 [LibList.make (abs n) v] 构造，其中 [abs] 将整数 [n] 转换为自然数。 *)

Parameter triple_array_make : forall n v,
  n >= 0 ->
  triple (val_array_make n v)
    \[]
    (funloc p => harray (LibList.make (abs n) v) p).

(** 或者，也可以【外延|Extensional】地描述 [make n v] 所生成的数组，
    即将其刻画为一个长度为 [n] 且所有元素均等于 [v] 的列表 [L]。 *)

Parameter triple_array_make' : forall n v,
  n >= 0 ->
  triple (val_array_make n v)
    \[]
    (funloc p => \exists L, harray L p
                 \* \[n = length L]
                 \* \[forall i, 0 <= i < n -> LibList.nth (abs i) L = v]).

(** 稍后我们会回过头讨论采用第一种表述（即使用 [LibList.make]）的优势。 *)

(** 操作 [val_array_length p] 返回分配在位置 [p] 处的数组长度。 *)

Parameter val_array_length : val.

(** [val_array_length] 的规约期望一个形如 [harray L p] 的堆谓词，并断言返回值等于
    逻辑列表 [L] 的长度。【后置条件|Postcondition】中重复出现 [harray L p]，
    以表明数组在该操作期间未被修改。 *)

Parameter triple_array_length : forall L p,
  triple (val_array_length p)
    (harray L p)
    (fun r => \[r = length L] \* harray L p).

(** 操作 [val_array_get p i] 返回位于位置 [p] 的数组中第 [i] 个单元的内容。 *)

Parameter val_array_get : val.

(** [val_array_get] 的规约如下。【前置条件|Precondition】以 [harray L p] 的形式描述数组，
    并附带前提要求索引 [i] 处于有效范围内，即大于等于零且严格小于 [L] 的长度。
    后置条件断言结果值为列表 [L] 的第 [i] 个元素，记作 [nth (abs i) L]。
    由于数组未发生变化，后置条件再次重复 [harray L p]。 *)

Parameter triple_array_get : forall L p i,
  0 <= i < length L ->
  triple (val_array_get p i)
    (harray L p)
    (fun r => \[r = LibList.nth (abs i) L] \* harray L p).

(** 操作 [val_array_set p i v] 更新位于位置 [p] 的数组中第 [i] 个单元的内容。 *)

Parameter val_array_set : val.

(** [val_array_set] 的规约具有与 [val_array_get] 相同的前置条件，即 [harray L p]
    以及约束 [0 <= i < length L]。其后置条件用形如 [harray L' p] 的谓词描述更新后的数组，
    其中 [L'] 是将列表 [L] 第 [i] 项更新为值 [v] 所得的列表，记作 [update (abs i) v L]。 *)

Parameter triple_array_set : forall L p i v,
  0 <= i < length L ->
  triple (val_array_set p i v)
    (harray L p)
    (fun _ => harray (LibList.update (abs i) v L) p).

#[global] Hint Resolve triple_array_get triple_array_set
                       triple_array_make triple_array_length : triple.

(** 上文展示了陈述 [array_make] 后置条件的两种方式：要么如 [triple_array_make] 那样，
    使用对应的逻辑操作来描述结果；要么如 [triple_array_make'] 那样，通过指定每个单元的值
    来外延地描述结果。类似的选择不仅出现在 [array_make] 中，也广泛存在于诸多数组操作里。
    对此并无绝对定则，但以下两点考量促使我们更偏好第一种风格。

    第一点是，如 [triple_array_make] 那样借助逻辑操作表达后置条件，得到的规约更为简洁。

    第二点涉及如何对一系列数组操作进行推理。例如，考虑如下程序片段：

OCaml:

    let t = Array.make n v in
    t.(i) <- w;
    t.(j)

    采用逻辑操作时，最终读取的值可表示为 [nth (abs j) (update (abs i) w (make n v))]。
    若 [i <> j]，则该表达式可直接通过改写化简为 [v]。换言之，全部推理均通过就地改写完成，
    无需借助额外假设。

    若采用外延刻画，则操作 [Array.make n v] 被描述为一个满足「对任意有效索引 [k] 均有
    [nth (abs k) L = v]」的数组 [L]。沿用同一风格，操作 [Array.set t i w] 将被描述为
    返回满足「[nth (abs i) L' = w] 且对任意满足 [k <> i] 的有效索引 [k] 均有
    [nth (abs k) L' = nth (abs k) L]」的数组 [L']。于是，最终值被描述为 [nth (abs j) L']。
    要在假设 [i <> j] 下证明该值等于 [v]，我们必须分别利用上述两条假设执行两步改写：
    [nth (abs j) L'] 等于 [nth (abs j) L]，进而等于 [v]。

    总之，两种方法皆可行。但只要能使用与程序函数对应的逻辑函数，假设便会更简洁，
    也更适合通过改写进行自动化化简。当然，定义此类逻辑函数可能带来一定开销，
    但若定理证明器的库中已有现成定义，则该开销为零。 *)

(* ================================================================= *)
(** ** 数组操作的小足迹规约 *)

(** 上文给出的大足迹规约足以验证操纵数组的顺序程序，但在验证并发更新同一数组中两个独立段的
    并行程序时就显得力不从心。事实上，即便对于某些顺序程序的验证，使用小足迹规约也同样有益，
    因为小足迹规约并不要求拥有整个数组，而只需拥有数组中特定子集的单元。

    例如，分治函数 [quicksort] 对给定范围内的单元进行排序。尽管 [quicksort] 并非并发函数，
    但使用小足迹规约后，我们就不必显式声明递归调用目标段之外的数组单元保持不变。

    接下来，我们给出操作单个单元与操作数组段的小足迹规约，随后展示快速排序的证明。 *)

(** 小足迹规约借助针对单个数组单元与头单元的堆谓词来表达。

    堆谓词 [hcell v p i] 断言数组 [p] 中索引为 [i] 的单元存储值 [v]。

    在内部实现上（下文将详述），[hcell v p i] 可定义为 [(p+1+i) ~~> v]，
    其中的 [+1] 对应于头单元。 *)

Parameter hcell : forall (v:val) (p:loc) (i:int), hprop.

(** 堆谓词 [hheader n p] 断言地址 [p] 处数组的头单元存储长度 [n]。
    在内部实现上，[hheader n p] 可定义为 [p ~~> n]。 *)

Parameter hheader : forall (n:int) (p:loc), hprop.

(** 要读取数组长度，只需提供该数组头字段对应的堆谓词即可。
    换言之，读取数组长度并不需要拥有该数组的任何元素单元。 *)

Parameter triple_array_length_hheader : forall n p,
  triple (val_array_length p)
    (hheader n p)
    (fun r => \[r = (n:int)] \* hheader n p).

(** 要读写给定的数组单元，只需提供与该单元关联的 [hcell] 谓词即可，
    无需拥有头单元或数组中的其他单元。 *)

Parameter triple_array_get_hcell : forall p i v,
  triple (val_array_get p i)
    (hcell v p i)
    (fun r => \[r = v] \* hcell v p i).

Parameter triple_array_set_hcell : forall p i v w,
  triple (val_array_set p i v)
    (hcell w p i)
    (fun _ => hcell v p i).

(** 注：从技术上讲，ML 运行时会在 [get] 和 [set] 操作上执行【边界检查|Bound Check】，
    以确保提供的索引落在数组范围内。这些边界检查操作确实会读取头字段。因此，乍看之下
    [get] 和 [set] 的规约似乎应当包含头单元。然而，验证程序正确性时实际上并不需要提供
    [hheader] 谓词。另一方面，若要形式化验证一个【运行时系统|Runtime System】，则可以论证
    头单元是只读单元，其访问权限可在客户代码与运行时系统之间「拆分」。这种「拆分」机制的
    实现依赖于【分数权限|Fractional Permissions】，这一分离逻辑概念略超出本课程范围。 *)

(* ================================================================= *)
(** ** 数组段的堆谓词 *)

(** 至此，我们已介绍了用 [hheader] 与 [hcell] 表达的小足迹规约。但通过
    [val_array_make n v] 创建数组时，产生的是形如 [harray L p] 的堆谓词。
    因此，我们还需说明如何将 [harray] 谓词转换为一个 [hheader] 谓词与一组 [hcell]
    谓词的【分离合取|Separating Conjunction】。 *)

(** 辅助谓词 [hseg L p j] 描述一个【数组段|Array Segment】：它刻画谓词 [hcell]
    在从索引 [j] 开始的一组连续单元上的【迭代分离合取|Iterated Separating Conjunction】，
    各单元元素由列表 [L] 描述。例如，[hseg (x0::x1::x2::nil) p j] 对应于
    [hcell x0 p (j+0) \* hcell x1 p (j+1) \* hcell x2 p (j+2)]。在内部，这对应于
    地址 [p+1+j]、[p+2+j] 和 [p+3+j] 处的单元，跳过了位于地址 [p+j] 的头单元。 *)

Fixpoint hseg (L:list val) (p:loc) (j:int) : hprop :=
  match L with
  | nil => \[]
  | x::L' => (hcell x p j) \* (hseg L' p (j+1))
  end.

(** 若列表 [L] 为空，则 [hseg nil p j] 等价于空堆谓词。特别地，它并不断言 [j] 是数组中的
    有效索引。（本引理及下一引理的证明出现在文件后文。） *)

Parameter hseg_nil : forall p j,
  hseg nil p j = \[].

(** 若列表 [L] 为单元素列表，则 [hseg (v::nil) p j] 等价于 [hcell v p j]。 *)

Parameter hseg_one : forall v p j,
  hseg (v::nil) p j = hcell v p j.

(** 一项关键结果刻画了如何将一段连续单元拆分为两部分。具体而言，描述元素为 [(L1++L2)] 的
    段的堆谓词，可拆分为描述前段元素 [L1] 的谓词与描述后段元素 [L2] 的谓词。
    这两部分随时可以重新合并为原形式，如下方陈述中的等号所示。 *)

Parameter hseg_app : forall p j L1 L2,
    hseg (L1 ++ L2) p j
  = hseg L1 p j \* hseg L2 p (j + length L1).

(** 在程序验证中，有两个推论十分实用。引理 [hseg_cons] 分离出数组段的首个单元，
    而引理 [hseg_last] 分离出数组段的末尾单元。 *)

Lemma hseg_cons : forall v p j L,
  hseg (v::L) p j = hcell v p j \* hseg L p (j+1).
Proof using. auto. Qed.

Lemma hseg_last : forall v p j L,
  hseg (L&v) p j = hseg L p j \* hcell v p (j+length L).
Proof using. intros. rewrite hseg_app. rewrite hseg_cons, hseg_nil. xsimpl. Qed.

(** 这两条推论本身还有进一步的等价改写形式，便于将分离出的头尾单元重新合并回去。 *)

(** 它们的陈述并不要求偏移量在语法上严格形如 [j + 1] 或 [j + length L1]，
    而是引入算术等式，这类等式通常可由 [math] 【策略|Tactic】处理。 *)

Lemma hseg_cons_r : forall L v p j1 j2,
  j2 = j1 + 1 ->
  hcell v p j1 \* hseg L p j2 ==> hseg (v::L) p j1.
Proof using. intros. subst. rewrite* hseg_cons. Qed.

Lemma hseg_app_r : forall p L1 L2 j1 j2,
  j2 = j1 + length L1 ->
  hseg L1 p j1 \* hseg L2 p j2 ==> hseg (L1 ++ L2) p j1.
Proof using. intros. subst. rewrite* hseg_app. Qed.

Lemma hseg_last_r : forall v p j L j',
  j' = (j+length L) ->
  hseg L p j \* hcell v p j' ==> hseg (L&v) p j.
Proof using. intros. subst. rewrite* hseg_last. Qed.

(* ================================================================= *)
(** ** 基于段的数组操作派生规约 *)

(** 在推理操作数组段的程序（如 [quicksort]）时，完全使用 [hheader] 与 [hseg] 来规约
    [make]、[length]、[get] 和 [set] 会很方便。前文已给出的引理 [triple_array_length_header]
    用 [hheader] 规约了 [length]。对于其他操作，我们考虑如下派生规约。 *)

 Parameter triple_array_make_hseg : forall n v,
  n >= 0 ->
  triple (val_array_make n v)
    \[]
    (funloc p => hheader (abs n) p \* hseg (LibList.make (abs n) v) p 0).

Parameter triple_array_get_hseg : forall L p i j,
  0 <= i - j < length L ->
  triple (val_array_get p i)
    (hseg L p j)
    (fun r => \[r = LibList.nth (abs (i-j)) L] \* hseg L p j).

Parameter triple_array_set_hseg : forall L p i j v,
  0 <= i - j < length L ->
  triple (val_array_set p i v)
    (hseg L p j)
    (fun _ => hseg (LibList.update (abs (i-j)) v L) p j).

(* ================================================================= *)
(** ** 快速排序的安全性验证 *)

Module QuickSort.
Export NotationForVariables.

(** 下面我们通过对分治函数 [quicksort] 进行推理，来展示这些基于段的规约的优势。
    为简化起见，假设数组存储的是整数值。快速排序的实现采用标准做法，借助辅助函数 [pivot]。
    操作 [pivot p i n] 处理数组 [p] 中从索引 [i] 开始、包含 [n] 个元素的数组段。
    它首先从该段中任选一个元素作为枢轴，随后重排段内元素，将小于等于枢轴的值与大于枢轴的值
    分隔开，并返回枢轴值最终在该段中存放的索引。

    OCaml:

  let pivot p i n = ...
    (* [pivot] 修改数组 [p]，并返回枢轴值 [x] 的索引 [j]（满足 [i <= j < i+n]），
       使得范围 [i .. j-1] 内的元素小于等于 [x]，
       而范围 [j+1 .. i+n-1] 内的元素大于 [x]。 *)

  (* [quicksort] 对数组 [p] 中索引范围 [i .. i+n-1] 内的元素排序。 *)
  let rec quicksort p i n =
    if n > 1 then begin
      let j = pivot p i n in
      let n1 = j - i in
      quicksort p i n1;
      quicksort p (j+1) (n-n1-1)
    end
*)

(** 在确立 [quicksort] 的完整【功能正确性|Functional Correctness】之前，
    我们先作为热身确立其【安全性|Safety】与【停机|Termination】。
    该论证的核心是借助数组段规约证明每次数组访问均有效。安全性证明抓住了其中涉及的
    所有权推理本质，包括跨越递归调用的框架化过程。在「更多细节」一节中，
    我们将推广该证明，进一步表明 [quicksort] 确实正确地排序了输入数组。 *)

(** 首先看 [pivot]。

    其安全性规约断言 [pivot p i n] 操作数组 [p] 中从索引 [i] 开始、长度为 [n] 的区间。
    该区间在前置条件中由列表 [L] 描述，在后置条件中由列表 [L'] 描述。
    列表 [L'] 分解为 [L1 ++ x :: L2]，其中 [x] 表示枢轴值。 *)

(** 在完整正确性证明中，我们还会进一步断言 [L1] 仅包含不大于 [x] 的值，而 [L2] 仅包含
    大于 [x] 的值；不过为了确立安全性，这些断言尚不需要。 *)

Parameter val_pivot : val.

Parameter triple_pivot_safety : forall p i n L,
  n = length L ->
  n >= 1 ->
  triple (val_pivot p i n)
    (hseg L p i)
    (fun r => \exists (j:int), \[r = val_int j] \*
              \exists (x:int) (L' L1 L2:list val), hseg L' p i \* \[
                  length L' = length L
               /\ L' = L1 ++ val_int x :: L2
               /\ j - i = length L1 ]).

(** 接下来，递归函数 [quicksort p i n] 对数组 [p] 中从索引 [i] 开始、长度为 [n] 的段排序。 *)

Definition val_quicksort : val :=
  <{ fix 'f 'p 'i 'n =>
       let 'b = 'n > 1 in
       if 'b then
         let 'j = val_pivot 'p 'i 'n in
         let 'n1 = 'j - 'i in
         'f 'p 'i 'n1;
         let 'i2 = 'j + 1 in
         let 'n3 = 'n - 'n1 in
         let 'n2 = 'n3 - 1 in
         'f 'p 'i2 'n2
       end }>.

(** **** 练习： 4 stars，标准，特别有用 (triple_quicksort_safety)

    证明 [quicksort] 仅在目标数组段上操作，而不干扰数组的其他单元。
    这一性质由下方规约刻画。提示：使用 [xapp triple_pivot_safety] 来对 [pivot] 的调用进行推理。 *)

Lemma triple_quicksort_safety : forall p i n L,
  n = length L ->
  i >= 0 ->
  triple (val_quicksort p i n)
    (hseg L p i)
    (fun _ => \exists L', \[length L' = length L] \* hseg L' p i).
Proof using.
  introv Hn Hi. gen i L. induction_wf IH: (downto 0) n. intros.
 (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 有序列表的形式化 *)

Section SortedLists.

(** 为将上述安全性证明精化为功能正确性证明，我们首先需要形式化【排列|Permutation】与有序性的概念。

    谓词 [permut L L'] 断言 [L'] 是 [L] 的一个排列。 *)

Inductive permut (A:Type) : list A -> list A -> Prop :=
  | permut_mid : forall L1 L2 L3 L4,
      permut (L1 ++ L2 ++ L3 ++ L4) (L1 ++ L3 ++ L2 ++ L4)
  | permut_trans : forall L3 L1 L2,
      permut L1 L2 ->
      permut L2 L3 ->
      permut L1 L3.

(** 谓词 [permut] 具有自反性与对称性。 *)

Lemma permut_refl : forall A (L:list A),
  permut L L.
Proof using. intros. applys permut_mid (@nil A) (@nil A) (@nil A) L. Qed.

Lemma permut_sym : forall A (L1 L2: list A),
  permut L1 L2 ->
  permut L2 L1.
Proof using.
  introv M. induction M.
  { applys* permut_mid. }
  { applys* permut_trans IHM2. }
Qed.

#[local] Hint Resolve permut_refl.

(** 若 [L'] 是 [L] 的排列，则两者长度相同。 *)

Lemma permut_length : forall A (L L':list A),
  permut L L' ->
  length L = length L'.
Proof using. introv M. induction M; rew_list in *; try math. Qed.

(** 若 [L1'] 是 [L1] 的排列且 [L2'] 是 [L2] 的排列，则 [L1' ++ L2'] 是 [L1 ++ L2] 的排列。 *)

Lemma permut_app : forall A (L1 L2 L1' L2':list A),
  permut L1 L1' ->
  permut L2 L2' ->
  permut (L1 ++ L2) (L1' ++ L2').
Proof using.
  introv M1 M2. applys permut_trans (L1' ++ L2).
  { clear M2. induction M1.
    { rew_list. applys permut_mid. }
    { applys* permut_trans IHM1_2. } }
  { clear M1. induction M2.
    { repeat rewrite <- (app_assoc L1'). applys permut_mid. }
    { applys* permut_trans IHM2_2. } }
Qed.

(** 关于 [cons] 与 [last] 的实用推论： *)

Lemma permut_cons : forall A (x:A) L1 L1',
  permut L1 L1' ->
  permut (x :: L1) (x :: L1').
Proof using. intros. applys* permut_app (x::nil) L1 (x::nil) L1'. Qed.

Lemma permut_last : forall A (x:A) L1 L1',
  permut L1 L1' ->
  permut (L1 & x) (L1' & x).
Proof using. intros. applys* permut_app L1 (x::nil) L1' (x::nil). Qed.

(** 交换相邻元素或将首元素移至末尾均得到有效排列。 *)

Lemma permut_swap_first_two : forall A (x y : A) (L:list A),
  permut (x :: y :: L) (y :: x :: L).
Proof using.
  intros. applys permut_mid (@nil A) (x::nil) (y::nil) L.
Qed.

Lemma permut_swap_first_last : forall A (x : A) (L:list A),
  permut (x::L) (L&x).
Proof using.
  intros. applys_eq (>> permut_mid (@nil A) (x::nil) L (@nil A)). rew_list*.
Qed.

(** 若性质 [P] 对列表 [L] 的所有元素成立，则它对 [L] 的任意排列的所有元素也成立。 *)

Lemma permut_Forall : forall A (P:A->Prop) L L',
  Forall P L ->
  permut L L' ->
  Forall P L'.
Proof using.
  introv N M. gen N. induction M; intros; auto.
  { repeat rewrite Forall_app_eq in *. autos*. }
Qed.

(** 谓词 [sorted L] 断言 [L] 是一个有序的整数列表。 *)

Inductive sorted : list int -> Prop :=
  | sorted_nil :
     sorted nil
  | sorted_one : forall x,
     sorted (x :: nil)
  | sorted_cons : forall x y L,
     x <= y ->
     sorted (y :: L) ->
     sorted (x :: y :: L).

(** 命题 [list_of_gt x L] 断言 [L] 中的所有元素均大于 [x]。对称地，
    命题 [list_of_le x L] 断言 [L] 中的所有元素均不大于 [x]。 *)

Definition list_of_gt (x:int) (L:list int) : Prop :=
  Forall (fun y => y > x) L.

Definition list_of_le (x:int) (L:list int) : Prop :=
  Forall (fun y => y <= x) L.

(** 下面给出验证排序算法的两条关键引理。

    第一，若 [L] 有序，则在 [L] 头部添加一个不大于 [L] 中各元素的元素 [x]，所得列表仍有序。 *)

Lemma sorted_cons_gt : forall x L,
  list_of_gt x L ->
  sorted L ->
  sorted (x :: L).
Proof using.
  introv N M. destruct L as [|].
  { applys sorted_one. }
  { lets (Hv&_): Forall_cons_inv N. applys* sorted_cons. math. }
Qed.

(** 第二，若 [L1] 有序、[x] 不小于 [L1] 中的各元素，且 [x::L2] 有序，
    则 [L1 ++ x :: L2] 有序。 *)

Lemma sorted_app_le : forall x L1 L2,
  list_of_le x L1 ->
  sorted L1 ->
  sorted (x :: L2) ->
  sorted (L1 ++ x :: L2).
Proof using.
  introv N M1 M2. induction M1; rew_list in *. { auto. }
  { lets (Hv&_): Forall_cons_inv N. applys* sorted_cons. }
  { lets (_&N'): Forall_cons_inv N. applys* sorted_cons. }
Qed.

End SortedLists.

(* ================================================================= *)
(** ** 整数值数组的形式化 *)

(** 为给 [quicksort] 及其他操纵整数列表的函数编写规约，引入转换函数 [vals_int] 会很方便，
    它将整数列表（类型 [list int]）转换为值列表（类型 [list val]）。

    特别地，[hseg (vals_int L) p i] 描述一个存放整数值的数组段。 *)

Definition vals_int (L:list int) : list val :=
  LibList.map val_int L.

(** 为便于对 [vals_int] 进行推理，我们将下方给出的改写规则加入 [rew_list] 和 [rew_listx] 策略。
    这两个策略借助 Rocq 的 [autorewrite] 策略执行【正规化|Normalization】。
    理想情况下，我们会用单一策略 [rew_list] 处理所有列表相关的改写规则。
    遗憾的是，当改写规则数据库过于庞大时，[autorewrite] 会变得很慢。
    因此，TLC 库采用了双层设计：策略 [rew_list] 仅包含最常用的改写规则，
    而策略 [rew_listx] 较慢但涵盖全部改写规则。 *)

Lemma vals_int_nil :
  vals_int nil = nil.
Proof using. intros. unfold vals_int. rew_listx*. Qed.

Lemma vals_int_cons : forall x L,
  vals_int (x :: L) = val_int x :: vals_int L.
Proof using. intros. unfold vals_int. rew_listx*. Qed.

Lemma vals_int_app : forall L1 L2,
  vals_int (L1 ++ L2) = vals_int L1 ++ vals_int L2.
Proof using. intros. unfold vals_int. rew_listx*. Qed.

Lemma vals_int_last : forall x L,
  vals_int (L & x) = vals_int L & val_int x.
Proof using. intros. unfold vals_int. rew_listx*. Qed.

Lemma length_vals_int : forall L,
  length (vals_int L) = length L.
Proof using. intros. unfold vals_int. rew_listx*. Qed.

#[export] Hint Rewrite vals_int_nil vals_int_cons vals_int_app
    vals_int_last length_vals_int : rew_list.
#[export] Hint Rewrite vals_int_nil vals_int_cons vals_int_app
    vals_int_last length_vals_int : rew_listx.

(* ================================================================= *)
(** ** 快速排序的功能正确性 *)

(** 为验证 [quicksort]，我们需要精化 [pivot] 函数的规约以纳入功能正确性性质。

    枢轴操作的后置条件将段内元素描述为列表 [L']。该列表分解为 [L1 ++ x :: L2]，
    其中 [x] 对应枢轴。这一次，规约中包含了断言 [list_of_le x L1] 与 [list_of_gt x L2]。 *)

Parameter triple_pivot : forall n p i L,
  n = length L ->
  n >= 1 ->
  triple (val_pivot p i n)
    (hseg (vals_int L) p i)
    (fun r => \exists j, \[r = val_int j] \*
              \exists x L' L1 L2, hseg (vals_int L') p i \* \[
                  permut L L'
               /\ L' = L1 ++ x :: L2
               /\ j - i = length L1
               /\ list_of_le x L1
               /\ list_of_gt x L2 ]).

(** **** 练习： 5 stars，标准，可选 (triple_quicksort)

    证明 [quicksort] 对其参数指定的数组段进行排序。提示：使用 [xapp triple_pivot]。 *)

Lemma triple_quicksort : forall p i n L,
  n = length L ->
  i >= 0 ->
  triple (val_quicksort p i n)
    (hseg (vals_int L) p i)
    (fun _ => \exists L', \[permut L L' /\ sorted L']
                          \* hseg (vals_int L') p i).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 函数 [quicksort_full p] 对地址 [p] 处数组中存储的所有元素进行排序。 *)

Definition val_quicksort_full : val :=
  <{ fun 'p =>
       let 'n = val_array_length 'p in
       val_quicksort 'p 0 'n }>.

(** 谓词 [harray L p] 定义为 [hheader (length L) p] 与 [hseg L p 0] 的合取，
    前者表明头单元存储列表 [L] 的长度，后者描述从数组首个单元到末尾单元的「完整」数组段。 *)

Parameter harray_eq : forall p L,
  harray L p = \exists n, \[n = length L] \* hheader n p \* hseg L p 0.

(** **** 练习： 2 stars，标准，可选 (triple_quicksort_full)

    证明 [val_quicksort_full] 对数组进行排序。提示：对 [harray_eq] 使用 [xchange] 与
    [xchange <-]，以在 [harray] 和 [hseg] 之间转换。 *)

Lemma triple_quicksort_full : forall p L,
  triple (val_quicksort_full p)
    (harray (vals_int L) p)
    (fun _ => \exists L', \[permut L L' /\ sorted L']
              \* harray (vals_int L') p).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End QuickSort.

(* ================================================================= *)
(** ** [hheader] 与 [hcell] 的实现 *)

Module Realization.

(** 至此，谓词 [hheader] 与 [hcell] 都是公理化的。下面我们展示如何基于类型为 [heap] 的
    具体内存状态表示来实现它们。随后，谓词 [hseg] 与 [harray] 便可在 [hheader] 与
    [hcell] 之上定义。

    遵循 ML 程序中已分配块的标准内存布局，我们将大小为 [n] 的 ML 风格数组表示为大小为
    [n+1] 的内存块。首个单元称为「头单元」，用于存储数组长度；其余单元存储数组元素。

    堆谓词 [hheader n p] 描述位置 [p] 处内容为 [n] 的单元。请记住，在对使用数组的程序
    进行推理时，[hheader] 的定义是不透明的，因此不存在程序员试图对修改头字段的代码进行
    推理的风险。 *)

Definition hheader (n:int) (p:loc) : hprop :=
  p ~~> (val_int n).

(** 由于 Rocq 的 [fold] 操作很少按用户预期的方式生效，我们给出一条引理将 [hheader]
    的定义改写为等式。根据方向不同，用该引理执行 [rewrite] 分别对应于 [unfold] 或
    [fold] 操作。更一般地，强烈建议为每个表示谓词都提供等式形式的重述引理。 *)

Lemma hheader_eq : forall p n,
  (hheader n p) = (p ~~> (val_int n)).
Proof using. auto. Qed.

(** 谓词 [hcell v p i] 断言地址 [p] 处数组中索引为 [i] 的单元存储值 [v]。
    我们此前非形式化地将其定义为断言内存中地址 [p+1+i] 处的单元存储值 [v]。
    因此，作为初步近似，谓词 [hcell v p i] 可定义为 [(p + 1 + abs i) ~~> v]。
    实际定义还内嵌了断言 [i >= 0]，以确保 [i] 指向有效索引且 [p + 1 + abs i]
    计算出预期的偏移量。 *)

Definition hcell (v:val) (p:loc) (i:int) : hprop :=
  ((p + 1 + abs i)%nat ~~> v) \* \[i >= 0].

(** 下方引理便于折叠或展开该定义。 *)

Lemma hcell_eq : forall v p i,
  (hcell v p i) = ((p + 1 + abs i)%nat ~~> v) \* \[i >= 0].
Proof using. auto. Qed.

(** 下方引理从 [hcell v p i] 中提取性质 [i >= 0]。 *)

Lemma hcell_nonneg : forall v p i,
  hcell v p i ==> hcell v p i \* \[i >= 0].
Proof using. unfold hcell. xsimpl*. Qed.

(* ================================================================= *)
(** ** [hseg] 与 [harray] 的实现 *)

(** 表示数组段的堆谓词 [hseg] 可如前所述基于 [hcell] 定义。 *)

Fixpoint hseg (L:list val) (p:loc) (j:int) : hprop :=
  match L with
  | nil => \[]
  | x::L' => (hcell x p j) \* (hseg L' p (j+1))
  end.

(** 表示完整数组的谓词 [harray] 可定义为描述头单元的 [hheader] 谓词与覆盖数组全部内容的
    [hseg] 谓词的组合。 *)

Definition harray (L:list val) (p:loc) : hprop :=
  hheader (length L) p \* hseg L p 0.

(** 引理 [harray_eq] 可用于折叠或展开 [harray]。 *)

Lemma harray_eq : forall p L,
  harray L p = \exists n, \[n = length L] \* hheader n p \* hseg L p 0.
Proof using. unfold harray. xsimpl*. { intros; subst*. } Qed.

(** 在证明关于 [hseg L p j] 的性质时，经常会遇到 [hseg L p j1] 与 [hseg L p j2]
    不匹配的情况，其中 [j1] 与 [j2] 可证相等却无法直接归一。为避免证明变得冗杂，
    下方引理及其关联提示非常有用。 *)

Lemma hseg_start_eq : forall L p j1 j2,
  j1 = j2 ->
  hseg L p j1 ==> hseg L p j2.
Proof using. intros. subst*. Qed.

#[local] Hint Extern 1 (hseg ?L ?p ?j1 ==> hseg ?L ?p ?j2) =>
  apply hseg_start_eq; math.

(** 现在我们证明本章前面介绍并使用过的引理 [hseg_nil]、[hseg_one] 与 [hseg_cons]。 *)

Lemma hseg_nil : forall p j,
  hseg nil p j = \[].
Proof using. auto. Qed.

Lemma hseg_one : forall v p j,
  hseg (v::nil) p j = hcell v p j.
Proof using. intros. simpl. xsimpl*. Qed.

Lemma hseg_cons : forall v p j L,
  hseg (v::L) p j = hcell v p j \* hseg L p (j+1).
Proof using. intros. simpl. xsimpl*. Qed.

(** **** 练习： 3 stars，标准，特别有用 (hseg_app)

    证明数组段的拆分引理。提示：[rew_list] 有助于化简列表操作；请记住 [xsimpl]
    可用于证明 [hprop] 上的等式。 *)

Lemma hseg_app : forall L1 L2 p j,
    hseg (L1 ++ L2) p j
  = hseg L1 p j \* hseg L2 p (j + length L1).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 数组段的聚焦引理 *)

(** 手头已有谓词 [harray L p] 时，分离出索引 [i] 处的单元往往很有用，即提取谓词
    [hcell v p i]，其中 [0 <= i < length L] 且 [v = LibList.nth (abs i) L]。
    通过「归还」谓词 [hcell v p i]，我们可以恢复原来的谓词 [harray L p]。 *)

Parameter harray_focus_read' : forall i L p,
  0 <= i < length L ->
      harray L p
  ==> let v := LibList.nth (abs i) L in
      (hcell v p i) \* (hcell v p i \-* harray L p).

(** 上述引理称为【聚焦引理|Focus Lemma】（在 Rust 术语中也称【借用引理|Borrowing Lemma】），
    它仅支持读取索引 [i] 处的「聚焦」单元，而不允许修改该单元的内容。事实上，若 [hcell v p i]
    被更新为 [hcell w p i]，则【魔杖|Magic Wand】 [hcell v p i \-* harray L p] 便无法再使用。

    幸运的是，我们可以直接将聚焦引理推广为支持更新的形式。下方给出的一般聚焦引理对更新操作后
    单元 [i] 可能包含的值 [w] 进行了【全称量化|Universal Quantification】。 *)

Parameter harray_focus' : forall i L p,
  0 <= i < length L ->
      harray L p
  ==> let v := LibList.nth (abs i) L in
         (hcell v p i)
      \* (\forall w, hcell w p i \-* harray (LibList.update (abs i) w L) p).

(** 聚焦引理至关重要。没有它们，我们就必须反复执行大量繁琐的拆分与合并步骤。 *)

(** **** 练习： 4 stars，标准，特别有用 (hseg_focus)

    证明以下针对数组【段】的聚焦引理。提示：虽然可以用归纳法证明，但借助
    [LibList.list_middle_inv]、[LibList.nth_middle] 与 [LibList.update_middle]
    可以得到更简洁的证明。此外，请记住引理 [Inhab_val] 证明了 [Inhab val]。 *)

Lemma hseg_focus_relative : forall (k:nat) L p j,
  0 <= k < length L ->
      hseg L p j
  ==> let v := LibList.nth k L in
         hcell v p (j+k)
      \* (\forall w, hcell w p (j+k) \-* hseg (LibList.update k w L) p j).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Arguments hseg_focus_relative : clear implicits.

(** 在上述陈述中，[k] 是相对于数组段起始位置的索引。聚焦引理也可以用绝对索引来表述。
    下文中的 [i] 表示目标段内的有效数组索引。 *)

Lemma hseg_focus : forall i L p j,
  0 <= i-j < length L ->
      hseg L p j
  ==> let v := LibList.nth (abs (i-j)) L in
         hcell v p i
      \* (\forall w, hcell w p i \-* hseg (LibList.update (abs (i-j)) w L) p j).
Proof using.
  introv Hk. xchange (hseg_focus_relative (abs (i-j))). { math. }
  math_rewrite (j + abs (i - j) = i). xsimpl.
Qed.

Arguments hseg_focus : clear implicits.

(** 我们可以从 [hseg] 的聚焦引理推导出 [harray] 的最终聚焦引理。 *)

Lemma harray_focus : forall i L p,
  0 <= i < length L ->
      harray L p
  ==> let v := LibList.nth (abs i) L in
         hcell v p i
      \* (\forall w, hcell w p i \-* harray (LibList.update (abs i) w L) p).
Proof using.
  introv Hi. unfold harray. xchange (hseg_focus i). { math. }
  math_rewrite (i - 0 = i). xsimpl. intros w.
  xchange (hforall_specialize w). xsimpl.
  rewrite* LibList.length_update.
Qed.

Arguments harray_focus : clear implicits.

(** **** 练习： 3 stars，标准，可选 (harray_focus_read)

    证明「只读聚焦」引理是一般聚焦引理 [harray_focus] 的直接推论。提示：使用
    [LibList.update_nth_same]。 *)

Lemma harray_focus_read : forall i L p,
  0 <= i < length L ->
      harray L p
  ==> let v := LibList.nth (abs i) L in
      hcell v p i \* (hcell v p i \-* harray L p).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Arguments harray_focus_read : clear implicits.

(* ################################################################# *)
(** * 可选内容 *)

(** 本节展示如何借助块分配与指针算术等更底层的原始操作来实现数组操作。 *)

(* ================================================================= *)
(** ** 指针算术的语义 *)

(** 操作 [val_ptr_add p n] 作用于指针 [p] 与整数 [n]，返回地址 [p+n]。
    换言之，它计算位置 [p] 处单元之后第 [n] 个单元的地址。
    我们假定 [val_ptr_add] 是语言的一个原始操作。 *)

Parameter val_ptr_add : prim.

(** 下方给出指针加法的求值规则与一般规约，两者均要求 [p+n] 为非负整数。 *)

Parameter eval_ptr_add : forall p n s Q,
  p + n >= 0 ->
  Q (val_loc (abs (p + n))) s ->
  eval s (val_ptr_add (val_loc p) (val_int n)) Q.

Lemma triple_ptr_add : forall (p:loc) (n:int),
  p + n >= 0 ->
  triple (val_ptr_add p n)
    \[]
    (fun r => \[r = val_loc (abs (p + n))]).
Proof using.
  introv R Hs. applys* eval_ptr_add. lets ->: hempty_inv Hs.
  applys hpure_intro. auto.
Qed.

(** 为使 TLC 库提供的 [math] 策略能够良好处理调用 [val_ptr_add] 时出现的形如 [p+n]
    的表达式，我们需要做一点微调：实例化 [math] 策略的一个钩子，将 [loc] 注册为该策略的
    透明类型。 *)

Ltac is_additional_arith_type T ::=
  match T with
  | loc => constr:(true)
  end.

(** 就本课程而言，我们只需将指针向后偏移非负个单元。下方给出简化后的规约，
    其前提为 [n >= 0] 而非 [p+n >= 0]。 *)

Lemma triple_ptr_add_nonneg : forall (p:loc) (n:int),
  n >= 0 ->
  triple (val_ptr_add p n)
    \[]
    (fun r => \[r = val_loc (p + abs n)%nat]).
Proof using.
  introv Hn. applys triple_conseq triple_ptr_add.
  { math. } { xsimpl. } { xsimpl. intros ? ->. fequal. math. }
Qed.

#[export]Hint Resolve triple_ptr_add_nonneg : triple.

(* ================================================================= *)
(** ** 底层块分配的语义 *)

(** 操作 [val_alloc n] 分配一个包含 [n] 个连续单元的块。从状态 [sa] 出发，它产生一个
    可表示为 [sb] 与 [sa] 并集的状态，其中 [sb] 由 [n] 个连续单元组成。在下方求值规则中，
    [Fmap.conseq ... p] 构造一个状态，包含从位置 [p] 开始、内容由列表 [L] 描述的一段单元。
    这些单元的内容均被指定为特殊值 [val_uninit]。 *)

Parameter val_alloc : val.

Parameter eval_alloc : forall n sa Q,
  n >= 0 ->
  (forall p sb,
    sb = Fmap.conseq (LibList.make (abs n) val_uninit) p ->
    p <> null ->
    Fmap.disjoint sa sb ->
    Q (val_loc p) (sb \u sa)) ->
  eval sa (val_alloc (val_int n)) Q.

(** [val_alloc] 的规约使用堆谓词 [hrange L p] 来描述一段连续单元，即由
    [Fmap.conseq L p] 生成的堆。[hrange] 的递归定义结构与 [hseg] 类似。 *)

Fixpoint hrange (L:list val) (p:loc) : hprop :=
  match L with
  | nil => \[]
  | x::L' => (p ~~> x) \* (hrange L' (p+1)%nat)
  end.

Lemma hrange_intro : forall L p,
  (hrange L p) (Fmap.conseq L p).
Proof using.
  intros L. induction L as [|L']; intros; rew_listx.
  { applys hempty_intro. }
  { simpl. applys hstar_intro.
    { applys* hsingle_intro. }
    { applys IHL. }
    { applys Fmap.disjoint_single_conseq. left. math. } }
Qed.

(** 于是，分配操作 [val_alloc] 的规约描述其产生一个由 [hrange] 刻画、内容为未初始化值
    列表的堆。注：在 ML 中，未初始化值绝不会暴露给程序员；[val_alloc] 仅供运行时系统在
    内部调用。 *)

Lemma triple_alloc : forall n,
  n >= 0 ->
  triple (val_alloc n)
    \[]
    (funloc p => hrange (LibList.make (abs n) val_uninit) p \* \[p <> null]).
Proof using.
  introv Hn Hsa. applys* eval_alloc. intros p sb Esb Hp D.
  lets ->: hempty_inv Hsa. applys hexists_intro p.
  rewrite hstar_hpure_l. split*. rewrite Fmap.union_empty_r.
  rewrite hstar_hpure_r. split*. subst sb. applys* hrange_intro.
Qed.

#[export]Hint Resolve triple_alloc : triple.

(* ================================================================= *)
(** ** 数组的底层实现 *)

(** 现在我们可以说明运行时系统如何借助 [val_alloc]、[val_ptr_add]（用于分配内存块与
    计算指针偏移）以及 [val_get]、[val_set]（用于读写单个内存单元）来实现数组的
    [length]、[get]、[set] 与 [make] 操作。 *)

Import NotationForVariables.

(** 获取数组 [length] 的操作通过读取存储在该数组头字段中的整数来实现。 *)

Definition val_array_length : val :=
  <{ fun 'p => val_get 'p }>.

(** 读取数组单元的操作 [val_array_get p i] 实现为读取位置 [p + 1 + abs i] 处的值。 *)

Definition val_array_get : val :=
  <{ fun 'p 'i =>
       let 'p1 = val_ptr_add 'p 1 in
       let 'q = val_ptr_add 'p1 'i in
       val_get 'q }>.

(** 向数组单元写入的操作 [val_array_set p i v] 实现为在位置 [p + 1 + abs i] 处写入 [v]。 *)

Definition val_array_set : val :=
  <{ fun 'p 'i 'v =>
       let 'p1 = val_ptr_add 'p 1 in
       let 'q = val_ptr_add 'p1 'i in
       val_set 'q 'v }>.

(** 辅助函数 [fill] 用于实现 [make]。操作 [fill p i n v] 将数组 [p] 中从索引 [i]
    开始的区间用 [n] 个值 [v] 填充。下方代码给出了 [fill] 的一个朴素递归实现。 *)

Definition val_array_fill : val :=
  <{ fix 'f 'p 'i 'n 'v =>
       let 'b = 'n > 0 in
       if 'b then
         val_array_set 'p 'i 'v;
         let 'm = 'n - 1 in
         let 'j = 'i + 1 in
         'f 'p 'j 'm 'v
       end }>.

(** 操作 [val_array_make n v] 创建一个长度为 [n] 且填充了值 [v] 的数组。
    其实现过程为：先在新地址 [p] 处分配一个长度为 [n+1] 的块，接着在头单元写入值 [n]，
    最后调用 [fill p 0 n v] 将数组 [p] 的 [n] 个单元均填充为值 [v]。 *)

Definition val_array_make : val :=
  <{ fun 'n 'v =>
       let 'm = 'n + 1 in
       let 'p = val_alloc 'm in
       val_set 'p 'n;
       val_array_fill 'p 0 'n 'v;
       'p }>.

(* ================================================================= *)
(** ** 数组底层操作的验证 *)

(** 现在我们可以证明上文给出的 [length]、[get]、[set] 与 [make] 的实现确实满足本章前面
    公理化的规约。为完成这些证明，我们需要将 [hheader] 的定义设为透明。 *)

Global Transparent hheader.

(** 我们还为 [xapp] 添加一条提示，以自动处理调用 [val_ptr_add] 与 [val_alloc]
    时产生的算术前置条件。 *)

#[local] Hint Extern 1 (_ >= _) => math : triple.

(** 此外，我们自定义紧跟在 Rocq 策略之后的「*」后缀的行为，使该符号触发对
    [eauto with maths] 的调用，而非 [eauto]。 *)

Local Ltac auto_star ::= eauto with maths.

(** 以下是小足迹规约的证明。 *)

Lemma triple_array_length_hheader : forall n p,
  triple (val_array_length p)
    (hheader n p)
    (fun r => \[r = n] \* hheader n p).
Proof using. xwp. unfold hheader. xapp. xsimpl*. Qed.

Lemma triple_array_get_hcell : forall v p i,
  triple (val_array_get p i)
    (hcell v p i)
    (fun r => \[r = v] \* hcell v p i).
Proof using.
  xwp. unfold hcell. xpull. intros Hi. xapp. xapp. xapp. xsimpl*.
Qed.

Lemma triple_array_set_hcell : forall p i v w,
  triple (val_array_set p i v)
    (hcell w p i)
    (fun _ => hcell v p i).
Proof using.
  xwp. unfold hcell. xpull. intros Hi. xapp. xapp. xapp. xsimpl*.
Qed.

(** 接着是操作数组段（[hseg]）的规约证明。 *)

Lemma triple_array_get_hseg : forall L p i j,
  0 <= i - j < length L ->
  triple (val_array_get p i)
    (hseg L p j)
    (fun r => \[r = LibList.nth (abs (i-j)) L] \* hseg L p j).
Proof using.
  introv M. xtriple. xchange* (hseg_focus i).
  xapp triple_array_get_hcell.
  xchange (hforall_specialize (nth (abs (i - j)) L)).
  rewrite* update_nth_same. { xsimpl*. }
Qed.

Lemma triple_array_set_hseg : forall L p i j v,
  0 <= i - j < length L ->
  triple (val_array_set p i v)
    (hseg L p j)
    (fun _ => hseg (LibList.update (abs (i-j)) v L) p j).
Proof using.
  introv M. xtriple. xchange* (hseg_focus i).
  xapp triple_array_set_hcell. xchange (hforall_specialize v).
Qed.

Lemma hseg_eq_hrange : forall L p,
  hseg L p 0 = hrange L (p+1)%nat.
Proof using.
  asserts M: (forall L (k:nat) p, hseg L p k = hrange L (p+1+k)%nat).
  { intros L. induction L; intros; simpl.
    { auto. }
    { math_rewrite (p + 1 + k + 1 = p + 1 + (k + 1))%nat.
      rewrite <- IHL. unfold hcell. xsimpl.
      { intros _. applys himpl_of_eq; fequals_rec; math. }
      { math. }
      { applys himpl_of_eq; fequals_rec; math. } } }
  intros. rewrite (M L 0%nat). fequals. math.
Qed.

Lemma triple_array_fill : forall n L p i v,
  n = length L ->
  triple (val_array_fill p i n v)
    (hseg L p i)
    (fun _ => hseg (LibList.make (abs n) v) p i).
Proof using.
  intros n. induction_wf IH: (downto 0) n.
  introv Hn. xwp. xapp. xif; intros C.
  { xapp triple_array_set_hseg. { math. }
    math_rewrite (abs (i - i) = 0%nat).
   destruct L as [|x L']; rew_list in *. { false. math. }
   rew_listx. xchange hseg_cons. xapp. xapp.
    xapp; try math. xchange <- hseg_cons.
    rewrites* (>> LibList.make_pos (abs n) v).
    math_rewrite* (abs (n-1) = abs n - 1)%nat. }
  { xval. math_rewrite (n = 0) in *.
    destruct L; rew_listx in *; tryfalse. auto. }
Qed.

Lemma triple_array_make_hseg : forall n v,
  n >= 0 ->
  triple (val_array_make n v)
    \[]
    (funloc p => hheader (abs n) p \* hseg (LibList.make (abs n) v) p 0).
Proof using.
  introv Hn. xwp. xapp. xapp. intros q Hq.
  math_rewrite (abs (n+1) = S (abs n)). rew_listx. simpl.
  xapp. xchange* <- (hheader_eq q). xchange <- hseg_eq_hrange.
  xapp triple_array_fill. rew_listx*. xval. xsimpl*.
  applys himpl_of_eq; fequals_rec; math.
Qed.

(** 最后是用 [harray] 表述的规约的证明。 *)

Lemma triple_array_get : forall L p i,
  0 <= i < length L ->
  triple (val_array_get p i)
    (harray L p)
    (fun r => \[r = LibList.nth (abs i) L] \* harray L p).
Proof using.
  introv M. xtriple. unfold harray. xapp triple_array_get_hseg. { math. }
  math_rewrite (i - 0 = i). xsimpl*.
Qed.

Lemma triple_array_set : forall L p i v,
  0 <= i < length L ->
  triple (val_array_set p i v)
    (harray L p)
    (fun _ => harray (LibList.update (abs i) v L) p).
Proof using.
  introv M. xtriple. unfold harray. xapp triple_array_set_hseg. { math. }
  math_rewrite (i - 0 = i). rew_listx. xsimpl*.
Qed.

Lemma triple_array_length : forall L p,
  triple (val_array_length p)
    (harray L p)
    (fun r => \[r = length L] \* harray L p).
Proof using.
  intros. xtriple. unfold harray. xapp triple_array_length_hheader. xsimpl*.
Qed.

Lemma triple_array_make : forall n v,
  n >= 0 ->
  triple (val_array_make n v)
    \[]
    (funloc p => harray (LibList.make (abs n) v) p).
Proof using.
  intros. xtriple. unfold harray. xapp triple_array_make_hseg. { math. }
  rew_listx. xsimpl*.
Qed.

End Realization.

(* ################################################################# *)
(** * 附录 *)

(* ================================================================= *)
(** ** 枢轴函数的验证 *)

Module Pivot.
Import QuickSort.
Local Ltac auto_star ::= eauto with maths.

(** 为求完整，我们在此收录 [pivot] 函数的形式化验证。遗憾的是，该证明中混杂了大量关于
    [vals_int] 转换函数的推理，其根源在于我们正在对无类型代码进行推理。
    实际的 CFML 工具为良型代码提供了专门的推理规则，从而完全避免了这类繁琐细节。

    我们考虑 [pivot] 函数的一个简单、未优化的实现。该实现采用递归方式，并执行一系列
    [swap] 操作。

OCaml:

   let swap =
    fun p j1 j2 ->
      let x1 = p.(j1) in
      let x2 = p.(j2) in
      p.(j1) <- x2;
      p.(j2) <- x1

  let pivot p i n =
    if n < 2 then i else begin
      let j = i+1 in
      let x = p.(i) in
      let y = p.(j) in
      if y <= x then begin
        swap p i j;
        pivot p j (n-1);
      end else begin
        swap p j k;
        pivot p i (n-1)
      end
*)

Definition val_array_swap : val :=
  <{ fun 'p 'j1 'j2 =>
      let 'x1 = val_array_get 'p 'j1 in
      let 'x2 = val_array_get 'p 'j2 in
      val_array_set 'p 'j1 'x2;
      val_array_set 'p 'j2 'x1 }>.

Definition val_pivot : val :=
  <{ fix 'f 'p 'i 'n =>
       let 'b = 'n < 2 in
       if 'b then
         'i
       else
         let 'x = val_array_get 'p 'i in
         let 'j = 'i + 1 in
         let 'y = val_array_get 'p 'j in
         let 'm = 'n - 1 in
         let 'c = 'y <= 'x in
         if 'c then
           val_array_swap 'p 'i 'j;
           'f 'p 'j 'm
         else
           let 'k = 'i + 'm in
           val_array_swap 'p 'j 'k;
           'f 'p 'i 'm }>.

(** 我们首先给出针对存储整数值的数组段的特化版 [array_get] 规约。 *)

Lemma triple_array_get_hseg_vals_int : forall (L:list int) p i j,
  0 <= i - j < length L ->
  triple (val_array_get p i)
    (hseg (vals_int L) p j)
    (fun r => \[r = LibList.nth (abs (i-j)) L] \* hseg (vals_int L) p j).
Proof using.
  introv M. xtriple. xapp triple_array_get_hseg. { rew_list. math. }
  xsimpl. unfolds vals_int. rewrite nth_map.   fequals. math.
Qed.

(** 接下来验证 [swap] 函数，它交换给定数组段中两个索引处的元素。 *)

Lemma triple_array_swap_seg : forall p i j1 j2 (L:list val),
  0 <= j1-i < length L ->
  0 <= j2-i < length L ->
  triple (val_array_swap p j1 j2)
    (hseg L p i)
    (fun _ =>
      hseg (LibList.update (abs (j2-i)) (LibList.nth (abs (j1-i)) L)
           (LibList.update (abs (j1-i)) (LibList.nth (abs (j2-i)) L) L)) p i).
Proof using.
  introv Hj1 Hj2. xwp.
  xapp triple_array_get_hseg. { math. }
  xapp triple_array_get_hseg. { math. }
  xapp triple_array_set_hseg. { math. }
  xapp triple_array_set_hseg. { rew_listx. math. } xsimpl.
Qed.

(** 我们推导一条针对元素出现在数组段中这一情形的特化 [swap] 规约。 *)

Lemma triple_array_swap_seg_lists : forall L1 L2 L3 x y p i j1 j2,
  j1 = i + length L1 ->
  j2 = i + length L1 + 1 + length L2 ->
  triple (val_array_swap p j1 j2)
    (hseg (L1 ++ x :: L2 ++ y :: L3) p i)
    (fun _ => hseg (L1 ++ y :: L2 ++ x :: L3) p i).
Proof using.
  hint Inhab_val. introv H1 H2. xapp triple_array_swap_seg; rew_list*.
  applys himpl_of_eq. fequal.
  math_rewrite (abs (j1 - i) = length L1).
  math_rewrite (abs (j2 - i) = (length L1 + 1 + length L2)%nat).
  rewrite nth_middle; [|rew_list*].
  asserts_rewrite (L1 ++ x :: L2 ++ y :: L3 = (L1 ++ x :: L2) ++ y :: L3).
  { rew_list*. }
  rewrite nth_middle; [|rew_list*]. rew_list.
  rewrite* update_middle.
  asserts_rewrite (L1 & y ++ L2 ++ y :: L3 = (L1 & y ++ L2) ++ y :: L3).
  { rew_list*. }
  rewrite* update_middle; rew_list*.
Qed.

(** 我们还推导一条针对元素与自身交换这一情形的特化 [swap] 规约。 *)

Lemma triple_array_swap_seg_self : forall L p i j1 j2,
  0 <= j1 - i < length L ->
  j2 = j1 ->
  triple (val_array_swap p j1 j2)
    (hseg L p i)
    (fun _ => hseg L p i).
Proof using.
  introv H1 ->. xapp* triple_array_swap_seg.
  do 2 rewrite* LibList.update_nth_same.
Qed.

(** 现在我们可以证明 [pivot] 函数了。为支持递归，我们还需在后置条件中进一步断言：
    在每次递归调用中，枢轴值 [x] 都位于所操作数组段的头部。该性质由附加断言
    [x = LibList.nth 0%nat L] 刻画。在验证 [quicksort] 时并不需要这条断言。 *)

Lemma triple_pivot' : forall n p i L,
  n = length L ->
  n >= 1 ->
  triple (val_pivot p i n)
    (hseg (vals_int L) p i)
    (fun r => \exists j, \[r = val_int j] \*
              \exists x L' L1 L2, hseg (vals_int L') p i \* \[
                  permut L L'
               /\ x = LibList.nth 0%nat L
               /\ L' = L1 ++ x :: L2
               /\ j - i = length L1
               /\ list_of_le x L1
               /\ list_of_gt x L2 ]).
Proof using.
  intros n. induction_wf IH: (downto 0) n; introv HL Hn. xwp.
  xapp. xif; intros C.
  { xval. xsimpl (>> i (LibList.nth 0%nat L) L (@nil int) (@nil int)).
    { auto. }
    { destruct L as [|x [|]]; rew_list in *; try (false; math). splits.
      { applys permut_refl. }
      { rew_listx*. }
      { rew_listx*. }
      { math. }
      { applys Forall_nil. }
      { applys Forall_nil. } } }
  { xapp* triple_array_get_hseg_vals_int.
    xapp. xapp* triple_array_get_hseg_vals_int.
    xapp. xapp.
    math_rewrite (abs (i - i) = 0%nat).
    math_rewrite (abs (i + 1 - i) = 1%nat).
    lets* (x&L'&->): length_pos_inv_cons L. rew_list in *.
    lets* (y&L''&->): length_pos_inv_cons L'. rew_listx.
    xif; intros C'.
    { xapp (>> triple_array_swap_seg_lists
             (@nil val) (@nil val) (vals_int L'')); rew_list*.
      xchange hseg_cons. rew_list in *. xapp (>> IH (x::L'')); rew_list*.
      intros j' x' L' L1' L2' (HP&Hx&HE&Hji&Hle&Hgt). rew_listx in Hx. subst x'.
      xchange <- hseg_cons. xsimpl* (>> j' x (y::L') (y::L1') L2'). splits.
      { subst L'. applys permut_trans. applys permut_swap_first_two.
        applys* permut_cons. }
      { subst L'. rew_list*. }
      { subst L'. rew_list*. }
      { rew_list*. }
      { applys* Forall_cons. }
      { auto. } }
    { xapp. tests Cend: (L'' = nil).
      { rew_listx in *. xapp triple_array_swap_seg_self; rew_list*.
        change (val_int x::val_int y::nil) with ((val_int x::nil) & val_int y).
        xchange hseg_last. xapp (>> IH (x::nil)); rew_list*.
        intros j' L' x' L1' L2' (HP&Hx&HE&Hji&Hle&Hgt).
        lets HEQ: permut_length HP. subst L'. subst x'. rew_list in *.
        asserts ->: (L1' = nil). applys* length_zero_inv.
        asserts ->: (L2' = nil). applys* length_zero_inv.
        xchange hseg_last_r. { rew_listx. math. } rew_listx.
        xsimpl* (>> j' x (x::y::nil) (@nil int) (y::nil)); rew_listx. splits*.
        { applys permut_refl. }
        { applys* Forall_cons. } }
      { lets* (z&L'''&->): list_neq_nil_inv_last L''. rew_listx in *.
         xapp (>> triple_array_swap_seg_lists (val_int x :: nil)
          (vals_int L''') (@nil val) y z); rew_list*.
         replace (val_int x :: val_int z :: vals_int L''' & val_int y)
           with ((val_int x :: val_int z :: vals_int L''') & val_int y);
           [|rew_list*].
         xchange hseg_last.
         xapp (>> IH (x::z::L''')); rew_list*.
         intros j' x' L' L1' L2' (HP&Hx&HE&Hji&Hle&Hgt).
         lets HEQ: permut_length HP. rew_listx in *. subst x'.
         xchange hseg_last_r. { rew_list*. }
         xsimpl* (>> j' x (L1' ++ x :: L2' & y) L1' (L2'&y)). splits*.
         { subst L'. applys permut_trans. applys permut_swap_first_two.
           applys permut_trans. applys permut_swap_first_last.
           asserts_rewrite (L1' ++ x :: L2' & y = (L1' ++ x :: L2') & y).
           { rew_list*. }
           applys permut_last. applys permut_trans HP. applys permut_cons.
           applys permut_sym. applys permut_swap_first_last. }
         { subst L'. applys* Forall_last. }
         { subst L'. rew_listx*. } } } }
Qed.

(** 如前所述，该证明比我们期望的要长。（在 CFML 工具中该证明会简洁得多，
    因为在那里不变式无需提及 [vals_int] 转换函数。） *)

End Pivot.

(* 2026-12-11 18:05 *)
