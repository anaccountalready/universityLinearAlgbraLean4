import Test.Matrix
import Test.GaussianElimination
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Basic
import Paperproof
/-
Lean中的线性代数
Semimodules, Modules and Vector Spaces
类型类Module R M表示在类型M上的R-module结构，加法交换幺半群（monoid）M是在半环R上的module，如果满足标量乘法的分配律的话

定义Module R M实例需要先有Semiring R和AddCommMonoid M的实例，上述是依赖分离。

在通用数学使用中，semiring上的module也叫做semimodule，在field上的module也叫做vector space。这两者类型类无需分离因为这些需要可以通过改变类型类的实例在R或在M上来改变。

以下使用module作为semimodule，module，vector space的通用term，以及ring作为交换semiring，ring和field的通用term

(m为任意类型)m → ℕ 表示ℕ-semimodule (m→ ℚ表示ℚ-vector space)

ring是在自己之上的module，

Mathlib/LinearAlgebra/LinearIndependent中定义了module中的一个索引族的线性无关性：
表达set `s:Set M`是线性无关，将它看做被自己索引的族，写作`LinearIndependent R ((↑) : s → M)`

Mathlib/LinearAlgebra/Basis定义了module的bases

Mathlib/LinearAlgebra/Dimension/Basic定义了 the `rank` of `a module` as a cardinal,同时rank也作为向量空间的维度，一个线性映射的rank被定义为自己image的维度

Mathlib/LinearAlgebra/Dimension/Finrank定义了`finrank` of a module as a natural number，当rank无限时等于0


Matrices：

使用矩阵时，vector表示函数m→ α 的任意FIntype m。这是由poinwise的加法和乘法组成的定义在algebra/module/pi上的module(or vector space)结构。
行列向量的不同在于函数的选择。mulVec M v表示列向量的矩阵，Vecmul表示行向量的矩阵，从上可以得知向量是列向量。
如果使用mulVec和Vecmul过多，可以考虑使用linear map。

LinearMaps和Equivalences：

类型`M → [R]ₗ M₂`或者`LinearMap R M M₂`代表从R-module M到R-module M₂的R-线性映射。
这些时通过M类型的元素的行为来定义的。类型 `M ≃[R]ₗ M₂` 或者 `LinearEquiv R M M₂`时从M到M₂的可逆R-线性映射的类型。
Matrix.toLin中有矩阵到线性映射的形式化
Matrix.toLin'展示了Matrix.mulVec是linear equivalence 在Matrix m n R和 (n→ R) → [R]ₗ (m →  R)上

LinearMap.toMatrix用基ι for M₁, κ for M₂并且是这两边也是linear equivalence，当自己定义映射有显式的基时，允许可以计算行列式

矩阵和线性映射的不同：矩阵本质是entries的数组，线性映射本质是向量的行为，前者用于计算，后者用于不计算的证明


-/
/-!
# The Rank of a Matrix
-/
namespace Matrix
universe u
variable {R : Type u}
-- 向量组
variable {ι : Type u} [DecidableEq ι]
variable {V : ι → Type u}
open Matrix
#check Module
#eval Fin.last (6) -- 6
#eval List.ofFn (fun i => m i) -- [![1, 2, 1], ![2, 1, -1], ![1, 5, 4]] 矩阵转为列表
-- b (m x 1) A (m x n) A|b (m x (n + 1))
def augmentedMatrix {m n : ℕ }  (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec :(Fin m) → R): Matrix (Fin m) (Fin n.succ) R :=
  Matrix.of (fun i j =>
    if h : j.val < n then
      (coefficientMatrix i ⟨j.val, h⟩ :R) -- ⟨j.val, h⟩的类型是Fin m
    else
      (rVec i: R))

def augmentedMatrix' {m n : ℕ} (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec :(Fin m) → R): Matrix (Fin m) (Fin n ⊕ Fin 1) R :=
  Matrix.fromCols coefficientMatrix (Matrix.col (Fin 1) rVec)

-- lemma augmentedMatrix_eq {m n : ℕ } (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec :(Fin m) → R): augmentedMatrix' coefficientMatrix rVec = augmentedMatrix coefficientMatrix rVec := by
--   ext i j
--   rw [augmentedMatrix]

section rank_of_matrix
def num_of_nonezero_row [LinearOrderedField R] [Inhabited R] {m n : ℕ }  (A : Matrix (Fin m) (Fin n) R) : ℕ :=
  let rows := List.ofFn (fun i : (Fin m) => A i)  -- 获取所有行,转化为列表
  (rows.filter (fun row => ∃ j, row j ≠ 0)).length  -- 过滤非零行并计数
#eval num_of_nonezero_row (reduced_echelon_form_from_GaussJordan_eli  (hm := by linarith) (hn := by linarith) m) -- 2 ( -- !![2, 0, -2; 0, 1, 1; 0, 0, 0])

def rank_from_row_echelon_form [LinearOrderedField R] [Inhabited R] {m n : ℕ } (hm : m > 0) (hn : n > 0) (A : Matrix (Fin m) (Fin n) R): ℕ :=
  let reducedA : Matrix (Fin m) (Fin n) R  :=reduced_echelon_form_from_GaussJordan_eli hm hn A
  num_of_nonezero_row reducedA

#eval rank_from_row_echelon_form (hm := by linarith) (hn := by linarith) m -- 2
#check Matrix.mulVec
def solution_exists {m n : ℕ } [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m)→ R): Prop :=
   ∃ x : (Fin n) →  R, Matrix.mulVec coefficientMatrix  x= rVec

-- def has_unique_solution [LinearOrderedField R] [Inhabited R] {m : ℕ } (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rMatrix : (Fin m) →  R): Prop :=
--    ∃! x : (Fin n) →  R, coefficientMatrix *ᵥ x= rMatrix

-- theorem exists_solution_iff_rank_eq [LinearOrderedField R] [Inhabited R] {m : ℕ } (hm : m > 0) (hn : n > 0)(coefficientMatrix : Matrix (Fin m) (Fin n) R) (rMatrix : Matrix (Fin m) (Fin 1) R) (augementMatrix : Matrix (Fin m) (Fin n.succ) R := augmented_matrix hm hn coefficientMatrix rMatrix):
--     solution_exists coefficientMatrix rMatrix ↔ (rank_from_row_echelon_form hm (succ_gt_zero) augementMatrix) =  (rank_from_row_echelon_form hm hn coefficientMatrix) :=by
--   constructor
--   · {
--     intro solexists

--     }
--   · {
--     intro rank_eq
--     }

theorem rank_eqrank_def {m n : ℕ }[LinearOrderedField R][Inhabited R] (A: Matrix (Fin m) (Fin n) R) (hm : m >0) (hn : n > 0) : rank_from_row_echelon_form hm hn A = Matrix.rank A := by
  rw [Matrix.rank_eq_finrank_span_cols A]
  rw [rank_from_row_echelon_form]
  let B := reduced_echelon_form_from_GaussJordan_eli hm hn A

  have hB: LinearMap.range (A.mulVecLin) = LinearMap.range B.mulVecLin := by
    sorry
  sorry

/-
必要证明：
方程组有解，说明b可以经列向量组A线性表出，由此推出，向量组A|b和向量组A线性等价，因此有相同的秩，而这个两个向量组分别构成了矩阵B和A
充分性证明：
设两个矩阵有相同的秩，也就是说列向量组有相同的秩，设秩为r，那么向量组A中的极大线性无关组是由r个向量组成，那就先设A就是他的一个极大线性无关组，那么A也是A|b的极大线性无关组，因此向量b可以由A中的列向量线性表出，
-/
#check LinearEquiv.rank_eq
#check LinearEquiv
#check Matrix.rank_eq_finrank_span_cols
--方程组有解，说明b可以经列向量组A线性表出，由此推出，向量组A|b和向量组A线性等价（张成的空间一样）
lemma linearEquiv_if_solution_exists {m n : ℕ }[LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) (h : solution_exists coefficientMatrix rVec):
    Submodule.span R (Set.range (Matrix.transpose coefficientMatrix)) = Submodule.span R (Set.range (Matrix.transpose (augmentedMatrix coefficientMatrix rVec))) := by
    sorry
    -- apply Submodule.span_eq_span -- 相互包含
    -- · {
    --   refine Submodule.span_le.mp ?_ -- A ≤ [A|b]
    --   sorry
    --   }
    -- · {
    --   sorry
    --   }

lemma solution_exists_if_linearEquiv {m n : ℕ }[LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) (h : Submodule.span R (Set.range (Matrix.transpose coefficientMatrix)) = Submodule.span R (Set.range (Matrix.transpose (augmentedMatrix coefficientMatrix rVec)))):
    solution_exists coefficientMatrix rVec := by

    sorry
-- 线性等价则秩相等
lemma rank_eq_if_linearEquiv {m n : ℕ } [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) (h : solution_exists coefficientMatrix rVec):
    Matrix.rank coefficientMatrix = Matrix.rank (augmentedMatrix coefficientMatrix rVec) := by
    have h_eq1 : Submodule.span R (Set.range (Matrix.transpose coefficientMatrix)) = Submodule.span R (Set.range (Matrix.transpose (augmentedMatrix coefficientMatrix rVec))):= by
      apply linearEquiv_if_solution_exists coefficientMatrix rVec h
    rw [Matrix.rank_eq_finrank_span_cols coefficientMatrix]
    rw [Matrix.rank_eq_finrank_span_cols (augmentedMatrix coefficientMatrix rVec)]
    congr
    simp [h_eq1]
#check LinearEquiv.ofRankEq
#check  Set.range_eq_iff
-- 值相等则线性等价
lemma linearEquiv_if_rank_eq {m n : ℕ }[LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R)  (h : (Matrix.rank ((augmentedMatrix coefficientMatrix rVec))) =  (Matrix.rank coefficientMatrix) ) :
   Submodule.span R (Set.range (Matrix.transpose coefficientMatrix)) = Submodule.span R (Set.range (Matrix.transpose (augmentedMatrix coefficientMatrix rVec))) := by
    simp [Matrix.rank_eq_finrank_span_cols] at h
    apply Submodule.eq_of_le_of_finrank_eq
    · {
      apply Submodule.span_mono -- 转为包含关系
      rw [Set.range_subset_iff] --增加任意条件
      intro y -- 用于A
      let j : Fin (n + 1) := ⟨y.val, Nat.lt_succ_of_lt y.prop⟩
      use j -- 用于[A|b]
      ext k
      simp [augmentedMatrix, Matrix.transpose]
      split

      · rfl
      ·{
        have h1 : j.val < n := by
          rw [Fin.val_mk]
          exact y.prop
        contradiction
      }
      -- intro t ht
      -- rw [Set.mem_range] at ht
      -- obtain ⟨t, rfl⟩ := ht
      -- refine ⟨⟨t.val, lt_trans t.prop (Nat.lt_succ_self n)⟩, ?_⟩
      -- simp [augmentedMatrix]
      }
    · {
      apply symm
      apply h
      }

theorem exist_solution_iff_rank_eq {m n : ℕ } [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) :
    solution_exists coefficientMatrix rVec ↔ (Matrix.rank ((augmentedMatrix coefficientMatrix rVec))) =  (Matrix.rank coefficientMatrix) :=by
  constructor
  · {
    unfold solution_exists
    intro solexists
    apply symm
    apply (rank_eq_if_linearEquiv coefficientMatrix rVec solexists)
    }
  · {
    intro rank_eq
    apply solution_exists_if_linearEquiv coefficientMatrix rVec (linearEquiv_if_rank_eq coefficientMatrix rVec rank_eq)
    }

#check Matrix
end rank_of_matrix

end Matrix
/-!
## Rank and Solutions to Linear Systems
-/

/-!

-/
/-!
## Linear Independence and Dependence
-/
