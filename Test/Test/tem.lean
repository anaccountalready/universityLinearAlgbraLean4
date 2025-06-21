import Test.Matrix
import Test.GaussianElimination
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Basic

#check LinearEquiv.rank_eq
#check Matrix.compLinearEquiv
#check Matrix.toLinAlgEquiv_toMatrixAlgEquiv
#check LinearEquiv
#check Matrix.rank_eq_finrank_span_cols

def augmentedMatrix  (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec :(Fin m) → R): Matrix (Fin m) (Fin n.succ) R :=
  Matrix.of (fun i j =>
    if h : j.val < n then
      (coefficientMatrix i ⟨j.val, h⟩ :R) -- ⟨j.val, h⟩的类型是Fin m
    else
      (rVec i: R))
def solution_exists [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m)→ R): Prop :=
   ∃ x : (Fin n) →  R, Matrix.mulVec coefficientMatrix  x= rVec

--方程组有解，说明b可以经列向量组A线性表出，由此推出，向量组A|b和向量组A线性等价（张成的空间一样）
lemma linearEquiv_if_solution_exists [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) (h : solution_exists coefficientMatrix rVec):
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

lemma solution_exists_if_linearEquiv [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) (h : Submodule.span R (Set.range (Matrix.transpose coefficientMatrix)) = Submodule.span R (Set.range (Matrix.transpose (augmentedMatrix coefficientMatrix rVec)))):
    solution_exists coefficientMatrix rVec := by
    sorry
-- 线性等价则秩相等
lemma rank_eq_if_linearEquiv [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) (h : solution_exists coefficientMatrix rVec):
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
lemma linearEquiv_if_rank_eq [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R)  (h : (Matrix.rank ((augmentedMatrix coefficientMatrix rVec))) =  (Matrix.rank coefficientMatrix) ) :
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


theorem exist_solution_iff_rank_eq [LinearOrderedField R] (coefficientMatrix : Matrix (Fin m) (Fin n) R) (rVec : (Fin m) →  R) :
    solution_exists coefficientMatrix rVec ↔ (Matrix.rank ((augmentedMatrix coefficientMatrix rVec))) =  (Matrix.rank coefficientMatrix) :=by
  constructor
  · {
    unfold solution_exists
    intro solexists
    apply symm
    apply (rank_eq_if_linearEquiv coefficientMatrix rVec solexists)

    /-
    将Matrix定义在Module上
    证明两个Module可以相互转换
    使用LinearEquiv.rank_eq得证
    -/
    -- let M₁ := (coefficientMatrix.mulVecLin)
    -- let M₂ := (augmentedMatrix coefficientMatrix rVec).mulVecLin

    -- rw [Matrix.rank_eq_finrank_range_toLin coefficientMatrix ]
    -- have th1 : coefficientMatrix *ᵥ x = rVec →  (Matrix.rank coefficientMatrix) = (Matrix.rank (augmented_matrix hm hn coefficientMatrix rVec)) := by sorry


    -- have rank_M₁_M₂_eq : LinearMap.rank M₁ = LinearMap.rank M₂ := by
    --   apply LinearEquiv.rank_eq
    }
  · {
    intro rank_eq
    apply solution_exists_if_linearEquiv coefficientMatrix rVec (linearEquiv_if_rank_eq coefficientMatrix rVec rank_eq)
    }
