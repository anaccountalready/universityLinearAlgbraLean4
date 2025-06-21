import Test.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Paperproof
import Mathlib.Tactic.Explode
/-!
# theorems of Determinant

## Main definitions

 - `Determinant.cofactor`: 代数余子式

## Main results
 - `Determinant.sum_of_prod_row_confactor_zero`: n阶行列式的任一行的各元与另一行对应元的代数余子式乘积之和为零
-/

-- -- 定义一个排列 σ：1 ↦ 2, 2 ↦ 3, 3 ↦ 1
-- def σ : Equiv.Perm (Fin 3) :=
--   Equiv.swap (0 : Fin 3) (1 : Fin 3) * Equiv.swap (1 : Fin 3) (2 : Fin 3)
-- -- 应用排列 σ 到索引 0
-- #eval σ 0  -- 1
-- #check Equiv.Perm (Fin 3)
namespace Determinant
open Matrix

--#eval @Fin.succAbove 10 0 0 = @Fin.succAbove 10 0 1 -- ![ 1, 2, 3, 4, 5, 6, 7, 8, 10] 10个元素,跳过 0

variable {n : Type*}  [DecidableEq n]
variable {R : Type v} [CommRing R]

-- 定义代数余子式: (-1) ^ (i + j) * Mᵢⱼ, Mᵢⱼ表示矩阵A的第i行第j列的元素后的行列式
def cofactor {n : ℕ }(A : Matrix (Fin n.succ) (Fin n.succ) R) (i j: Fin n.succ) : R :=
  (-1) ^ (i + j : ℕ ) * det (A.submatrix i.succAbove j.succAbove)

theorem cofactor_apply {n : ℕ }(A : Matrix (Fin n.succ) (Fin n.succ) R) (i j : Fin n.succ ) :
              cofactor A i j = (-1) ^ (i + j : ℕ ) * det (A.submatrix i.succAbove j.succAbove) := by rfl
-- def A : Matrix (Fin 3) (Fin 3) ℤ :=
-- ![![1,2,3],
--  ![3,4,5],
--  ![6,7,8]]
-- #eval A.submatrix (Fin.succAbove 1 ) (Fin.succAbove 0 ) -- 2x2矩阵.succAbove) -- 2x2矩阵
-- #eval cofactor A 0 0 -- -3
-- (n+1)x(n+1)
/-- n阶行列式的任一行的各元与另一行对应元的代数余子式乘积之和为零-/
theorem sum_of_prod_row_cofactor_zero {n : ℕ }(A : Matrix (Fin (n.succ)) (Fin (n.succ)) R) (i j :Fin (n.succ) )(hij : i ≠ j) : ∑ k : Fin (n.succ), A i k * cofactor A j k = 0 :=by
  /-
  step1 :构造一个新矩阵A'：A的第j行被替换为第i行
  A:=
  !![Aᵢ₀, Aᵢ₁ ...; ... ;Aⱼ₀, Aⱼ₁ ...]
  A' :=
  !![Aᵢ₀, Aᵢ₁ ... ;... ;Aᵢ₀, Aᵢ₁ ...]
  step2: 左边 = det A'
  step3 : det A' = 0
  -/
  -- 构造新矩阵A'
  let A' : Matrix (Fin (n.succ)) (Fin (n.succ)) R :=
        (fun r c => if r = j then A i c else A r c)

  have hAA' : A i  = A' j  :=by
        simp [A']

  have haa' (x : Fin n.succ)(hxj : x ≠ j) : A x  = A' x := by
      simp [hxj,A']
-- A'的j行等于i行
  have hA'_row_eq : A' j  = A' i  := by
    simp [A',hij]
  trans det A'
  show ∑ k : Fin (n.succ), A i k * cofactor A j k = A'.det
  {
    rw[det_succ_row (A:= A') (i:= j)]
    simp[cofactor_apply,← hAA']
    -- 展开求和表达式从∑ 变成了 ∀
    apply Finset.sum_congr rfl
    intro x hx -- x : Fin (n + 1) ;hx : x ∈ Finset.univ

    rw [← mul_assoc,mul_comm (A i x)]
    congr-- 根据一致性分解目标

    show A.submatrix (j.succAbove ) x.succAbove = A'.submatrix (j.succAbove ) x.succAbove
    {
      -- 矩阵元素相等
      ext r c--As r c = A's r c对所有行列展开等式
      {
        simp only [submatrix_apply]
        by_cases h : j.succAbove r = j
        · {
            have h_false : j.succAbove r ≠ j := by
            {
              simp only [Fin.succAbove]
              -- cases lt_or_ge (r.castSucc) j
              -- case inl lt => simp [lt];exact ne_of_lt lt
              -- case inr ge => exact ne_of_gt (Nat.succ_le_succ (Basic.le_of_ge ge))
              by_cases h : r.castSucc < j
              {
                simp [h]
                exact ne_of_lt h
              }
              {
                simp [h]
                exact ne_of_gt (Nat.succ_le_succ (not_lt.mp h))
              }
            }
            exact False.elim (h_false h)
          }
        · {
              simp only [A',if_neg h,h]
          }
       }
    }
  }
  show det A' = 0
  {
      apply A'.det_zero_of_row_eq -- 重复行的行列式为0
      case i_ne_j => exact hij
      case hij => simp [hA'_row_eq]
  }

/--n阶行列式的任一列的各元与另一列对应元的代数余子式乘积之和为零-/
theorem sum_of_prod_col_cofactor_zero {n : ℕ }(A : Matrix (Fin (n.succ)) (Fin (n.succ)) R) (i j :Fin (n.succ) )(hij : i ≠ j) : ∑ k : Fin (n.succ), A k i * cofactor A k j = 0 :=by
  trans ∑ k : Fin n.succ, Aᵀ i k * cofactor Aᵀ j k
  show ∑ k : Fin n.succ, A k i * cofactor A k j = ∑ k : Fin n.succ, Aᵀ i k * cofactor Aᵀ j k
  {
    apply Finset.sum_congr rfl
    intro k hk
    have hA_transpose : Aᵀ i k = A k i := by simp [transpose_apply]
    simp [hA_transpose]
    congr 1
    have hcofactor_transpose : cofactor A k j = cofactor Aᵀ j k := by
    {
      simp [cofactor_apply]
      congr 1
      · simp [add_comm]
      · show (A.submatrix k.succAbove j.succAbove).det = (Aᵀ.submatrix j.succAbove k.succAbove).det
        {
          rw[ ← transpose_submatrix (A := A) (r_reindex := k.succAbove) (c_reindex := j.succAbove)] -- submatrix的转置
          apply symm
          apply det_transpose (M := A.submatrix k.succAbove j.succAbove) -- 行列式转置
        }
    }
    exact hcofactor_transpose
  }
  show ∑ k : Fin n.succ, Aᵀ i k * cofactor Aᵀ j k = 0
  {
    exact sum_of_prod_row_cofactor_zero (Aᵀ) i j hij
  }

-- #explode sum_of_prod_row_cofactor_zero
end Determinant
