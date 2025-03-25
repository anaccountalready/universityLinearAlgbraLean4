import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Basic

open Matrix

variable {n : ℕ} {R : Type*} [Semiring R] {A : Matrix (Fin (n.succ)) (Fin (n.succ)) R} {i j x : Fin (n.succ)}

-- lemma succAbove_eq_iff {n : ℕ} {j r : Fin (n.succ)} :
--     j.succAbove r = j ↔ r = j.castPred := by
--   rw [Fin.succAbove_eq_iff]
--   simp

-- lemma succAbove_ne_iff {n : ℕ} {j r : Fin (n.succ)} :
--     j.succAbove r ≠ j ↔ r ≠ j.castPred := by
--   rw [Fin.succAbove_ne_iff]
--   simp

-- theorem matrix_eq_succAbove :
--     A (j.succAbove r) (x.succAbove c) = A' (j.succAbove r) (x.succAbove c) := by
--   let A' : Matrix (Fin (n.succ)) (Fin (n.succ)) R :=
--     (fun r c => if r = j then A i c else A r c)
--   by_cases h : j.succAbove r = j
--   · -- Case 1: j.succAbove r = j
--     rw [h, A', if_pos rfl]
--     rw [succAbove_eq_iff] at h
--     rw [h]
--   · -- Case 2: j.succAbove r ≠ j
--     rw [A', if_neg h]
--     rw [succAbove_ne_iff] at h
--     rw [h]

#eval ((!![0, 1, 2; 3, 4, 5] : Matrix (Fin 2) (Fin 3) ℕ) 1 1)
-- 矩阵的逆
namespace Matrix
  def m2: Type := ℕ
  def n2 : Type := ℕ
  def α2 : Type := ℝ

  variable (A B: Matrix n2 n2 α2) [Fintype n2] [DecidableEq n2] [CommRing α2 ]

  -- 前置知识
  def matrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1,2],
    ![3,4]]
  #eval matrix1 0 0 -- 1
  #eval matrix1 0 1 -- 2

  def matrix1_adjugate : Matrix (Fin 2) (Fin 2) ℝ := adjugate matrix1

  def matrix1_det := matrix1.det
  #eval matrix1.det
  #eval (matrix1_adjugate * matrix1)

end Matrix
