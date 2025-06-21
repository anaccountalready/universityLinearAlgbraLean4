import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.LinearIndependent
import Paperproof


variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R : Type v} {M : Type w} [Field R]
variable [AddCommGroup M] [Module R M]  -- V is a vector space over R
open Matrix Polynomial Module
section eigenspace
def Meigenspace (A : Matrix n n R) (μ : R) := {v : n → R | A *ᵥ v = μ • v}
-- 每个μ 的输入产生一个特征空间的输出,不加fun μ 和最后的μ 也可以
def Meigenspace' (A : Matrix n n R): R → Submodule R (n → R):=fun μ => End.eigenspace (toLin' A) μ
def MUnifEigenvalues (A: Matrix n n R) :=  { μ : R // End.HasUnifEigenvalue (toLin' A) μ 1 }
abbrev MHasEigenvector (A : Matrix n n R) (μ : R) (x : (n → R)): Prop := End.HasUnifEigenvector (toLin' A) μ 1 x

def Meigenvalues (A: Matrix n n R) : Type _:= End.Eigenvalues (toLin' A) -- μ 的集合
/-hμ :保证无重复特征值;不同特征值对应的特征向量无关-/
theorem Meigenvectors_linearIndependent (A : Matrix n n R) (μ :n → R) (hμ : Function.Injective μ ) (v : n → n → R ) (h_eigenvec : ∀ i ,MHasEigenvector A (μ i) (v i)) :LinearIndependent R v := by
  apply End.eigenvectors_linearIndependent' (toLin' A) μ hμ v h_eigenvec
@[coe]
abbrev Meigenvalues.val (A : Matrix n n R) := End.Eigenvalues.val (toLin' A)

#check Finsupp.mk -- (support : Finset α) → (toFun : α → M) → (∀ (a : α), a ∈ support ↔ toFun a ≠ 0) → α →₀ M
def A : Matrix (Fin 2) (Fin 2) ℚ   := ![![3,2],![0,1]]
--(3-x)(1-x) = 3 -4x + x^2
set_option diagnostics true
#check (A.charpoly).IsRoot 1
-- #check reprPrec (End.UnifEigenvalues (toLin' A) 1)
#check End.eigenspace (toLin' A)
#check End.eigenspace.eq_1 (toLin' A)
#check (End.UnifEigenvalues.val (toLin' A) 1)

end eigenspace


/--可对角化的定义:存在可逆矩阵P和对角矩阵D,使得P⁻¹*A*P = D-/
def diagonalizable (A : Matrix n n R) := ∃ (P : Matrix n n R ) (D : Matrix n n R), Matrix.IsDiag D ∧ P⁻¹ * A * P = D
/--可对角化满足的条件,存在特征向量v(这些向量线性无关)和特征值μ,其中μ有n个不同的值,v作为列向量构成的矩阵对应P,μ作为对角线的矩阵构成D-/
def diagonalizable' [DecidableEq R] (A : Matrix n n R ):=
  ∃ (v : n → n → R) (μ : n → R) ,
    LinearIndependent R v
    ∧  (∀ i, A *ᵥ (v i ) = (μ i) • (v i) )
    ∧ (A.charpoly.roots.toFinset.card = (Fintype.card n ))
    ∧ (Matrix.of fun i j => v j i )⁻¹ * A * (Matrix.of fun i j => v j i ) = Matrix.diagonal μ
/--证明对角矩阵的转置等于它本身-/
lemma isDiag_transpose_eq_self {A : Matrix n n R} (h : A.IsDiag) : Aᵀ = A := by
  ext i j
  by_cases h' : i = j
  · rw [h', Matrix.transpose_apply]
  · {
    have h'' : Aᵀ.IsDiag :=by simp [h]
    rw [Matrix.IsDiag] at h
    rw [h]
    rw [Matrix.IsDiag] at h''
    rw [h'']
    simp [h']
    simp [h']
    }
/--证明上述两条定义等价-/
theorem diagonalizable_iff [DecidableEq R] (A : Matrix n n R) : diagonalizable A ↔ diagonalizable' A := by
  rw [diagonalizable, diagonalizable']
  apply Iff.intro
  · {
     rintro ⟨P, D, h_is_diag, h_eq⟩
     have hp_inv : Invertible P := sorry -- 证明P可逆
     let v : n → n → R := λ i =>  Pᵀ i
     let μ : n → R := λ i => D i i
     use v
     use μ
     constructor
     -- 线性无关
     · {
        apply linearIndependent_cols_of_isUnit
        rw [Matrix.isUnit_iff_isUnit_det]
        refine isUnit_iff_exists_inv.mpr ?_
        use P⁻¹.det
        rw [← Matrix.det_mul]
        rw [Matrix.mul_inv_of_invertible]
        simp
      }
     · {
        split_ands
        · {
          intro i
          show A *ᵥ v i = μ i • v i
          {
            simp [v,μ ]
            rw [Matrix.mulVec_eq_sum]
            simp
            have hd : P*D*P⁻¹ = A := by
            {
              rw [← h_eq,← mul_assoc,← mul_assoc]
              rw [Matrix.mul_inv_of_invertible ]
              simp
            }
            rw [hd.symm]
            repeat rw [Matrix.transpose_mul]
            rw [Matrix.transpose_nonsing_inv]
            have hD' : Dᵀ = D := by apply isDiag_transpose_eq_self h_is_diag
            rw [hD']
            sorry
          }

          }
        · {
          -- 证明A的特征多项式有n个不同的根
          sorry
          }
        · {
          show  (Matrix.of fun i j => v j i)⁻¹ * A * (Matrix.of fun i j => v j i) = diagonal μ
          {
            simp [v,μ ]
            have hh: (of fun i j ↦ P i j) = P := by rfl -- of 原矩阵得到的矩阵与原矩阵相等
            rw [hh]
            have hhd : (diagonal fun i ↦ D i i) = D :=by
            {
              ext i j
              by_cases h : i = j
              · rw [h, Matrix.diagonal_apply_eq]
              · {
                rw [Matrix.diagonal_apply_ne _ h,h_is_diag]
                simp [h]
              }
            }
            rw [hhd]
            simp [h_eq]
          }

          }
      }
    }
  · {
     rintro ⟨v, μ, h_indep, ⟨ h_eigenvec,h_n,h_eq⟩ ⟩
     let P : Matrix n n R := Matrix.of fun i j => v j i
     let D : Matrix n n R := Matrix.diagonal μ
     use P
     use D
     constructor
     · {
      show D.IsDiag
      simp [D,isDiag_diagonal]
      }
     · {
      show P⁻¹  * A * P = D -- 证明P * A * P⁻¹ = D,其中P是特征向量v构成的矩阵,D是特征值μ构成的对角矩阵
      simp [P,D]
      apply h_eq
      }
    }

/-以下为2x2的对角化-/
section matrix2x2
-- tactic `all_goals`
#check Matrix.charmatrix
example :  (Matrix.charmatrix A).det = ((X - C 3) * (X - 1) : ℚ[X]):= by
  unfold charmatrix
  simp [Matrix.det_fin_two]
  simp [A]
noncomputable def det_charmatrix2x2_charpoly (A : Matrix (Fin 2) (Fin 2) R): R[X] :=  X^2 -(C (A 0 0) + C (A 1 1)) * X + C (A 0 0) * C (A 1 1) - C (A 0 1) * C (A 1 0)

set_option diagnostics true
/-证明二维三角矩阵的特征多项式的根是对角线元素-/
lemma roots_char_trimatrix2x2 [DecidableEq R] (A : Matrix (Fin 2) (Fin 2) R) (hA : A 0 1 = 0 ∨ A 1 0 = 0) (hA' : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0):(det_charmatrix2x2_charpoly A).roots = {A 0 0, A 1 1}  := by
  have isroot :(det_charmatrix2x2_charpoly A).IsRoot (A 0 0) ∧ (det_charmatrix2x2_charpoly A).IsRoot (A 1 1) := by{
  rw [det_charmatrix2x2_charpoly]
  rcases hA with (h1 | h2)
  -- A 0 1 = 0
  · {
    simp [h1,zero_mul]
    split_ands
    repeat simp [add_mul,sub_add,← add_sub,mul_comm (A 1 1) (A 0 0),pow_two]
    }
  -- A 1 0 = 0
  · {
    simp [h2,mul_zero]
    split_ands
    repeat simp [add_mul,sub_add,← add_sub,mul_comm (A 1 1) (A 0 0),pow_two]
    }
  }
  symm
  have hp0 : det_charmatrix2x2_charpoly A ≠ 0 := by
    rw [det_charmatrix2x2_charpoly]
    apply_fun (·.coeff 2)
    simp
  by_cases h : (A 0 0) ≠ (A 1 1)
  · {
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · rw [Multiset.le_iff_subset (by simp [h])]
      intro a ha
      simp? at ha says simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      obtain rfl | rfl := ha
      · simpa [hp0] using isroot.1
      · simpa [hp0] using isroot.2
    · rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
      suffices h : (det_charmatrix2x2_charpoly A).natDegree = 1 + 1 from h ▸ (det_charmatrix2x2_charpoly A).card_roots'
      rw [det_charmatrix2x2_charpoly]
      compute_degree!
  }
  · {
    simp at h
    rw [h]
    -- 此处证明{A 1 1, A 1 1} = (det_charmatrix2x2_charpoly A).roots
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · {
      sorry
      }
    · {
      sorry
      }
    }
#eval (1: Matrix (Fin 2) (Fin 2) ℕ )
#check Matrix.inv_mul_of_invertible
--set_option trace.Meta.Tactic.simp.rewrite true --显示simp详细成功或者不成功的信息
/--证明2x2的三角矩阵可以对角化的条件是有两个不同的特征值-/
lemma trimatrix2x2_diagnolizable_if_differ_roots (A : Matrix (Fin 2) (Fin 2) R) (hA : (A 1 0 = 0∧ A 0 1 ≠ 0) ∨ (A 0 1 = 0 ∧ A 1 0 ≠ 0) ) (hA' : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0) (h'' : A 0 0 ≠ A 1 1) : diagonalizable A := by
  unfold diagonalizable
  have h_sub_ne : A 1 1 - A 0 0 ≠ 0 :=by
    intro contra
    apply h''
    rw [sub_eq_zero] at contra
    exact contra.symm
  have h_sub_ne' : A 0 0 - A 1 1 ≠ 0 :=by
    intro contra
    apply h''
    rw [sub_eq_zero] at contra
    exact contra
  rcases hA with ( ⟨ h10',h01'⟩ | ⟨ h01, h10⟩ )
  · {
    let P : R → R →  Matrix (Fin 2) (Fin 2) R:= fun (x1 x2 : R) => ![![x1,x2],![0 ,(((A 1 1)- (A 0 0)) * x2) / (A 0 1)]]
    let P1 : Matrix (Fin 2) (Fin 2) R := !![1, 1; 0, ((A 1 1 - A 0 0) / A 0 1)]
    let D : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![A 0 0, A 1 1]
    use P1
    use D
    constructor
    show D.IsDiag
    {
      -- ![![1,1],![0 ,((A 1 1)- (A 0 0)) / (A 0 1)]]
      -- ad - bc = ((A 1 1)- (A 0 0)) / (A 0 1)
      -- 1/(ad - bc) = (A 0 1) / ((A 1 1)- (A 0 0))
      -- (((A 1 1)- (A 0 0)) / (A 0 1),-1;0,1)
      -- 逆为 !![1,-(A 0 1) / ((A 1 1)- (A 0 0));0,(A 0 1) / ((A 1 1)- (A 0 0))]
      simp [Matrix.isDiag_diagonal,D]
    }
    show  P1⁻¹ * A * P1= D
    {
    let P1inv  : Matrix (Fin 2) (Fin 2) R :=  !![1, -((A 0 1) / ((A 1 1)- (A 0 0)));0,(A 0 1) / ((A 1 1)- (A 0 0))]
    have hp : (P1inv) * (P1)= 1:=by
    {
        simp [P1inv,P1]
        apply Matrix.ext
        intros i j
        fin_cases i <;> fin_cases j
        · {
          simp
          }
        · {
          simp
          have h1 : 1 + -(A 0 1 / (A 1 1 - A 0 0) * ((A 1 1 - A 0 0) / A 0 1)) = 0 :=by
          {
            set T := A 1 1 -A 0 0 with hT --修改为T
            set TA := A 0 1 with hTA --修改为TA
            rw [add_comm]
            simp [mul_div]
            have th: TA / T * T / TA = 1 := by
              rw [div_mul_cancel₀,div_self]
              apply h01'
              apply h_sub_ne
            simp [th]
          }
          apply h1
          }
        · {
          simp
          }
        · {
          simp
          have h1 : A 0 1 / (A 1 1 - A 0 0) * ((A 1 1 - A 0 0) / A 0 1) = 1 :=by
            rw [div_mul_comm]
            set T := A 1 1 -A 0 0 with hT --修改为T
            set TA := A 0 1 with hTA --修改为TA
            rw [div_right_comm,div_self,div_mul_cancel₀]
            apply h01'
            apply h_sub_ne
          apply h1
          }
    }
    have Pinv : P1⁻¹ = P1inv := by
    {
      apply Matrix.inv_eq_left_inv hp
    }
    rw [Pinv]
    simp [P1,P1inv,D]
    set T := A 1 1 -A 0 0 with hT --修改为T
    set TA := A 0 1 with hTA --修改为TA
    have A_apply : A = !![A 0 0,A 0 1;A 1 0, A 1 1]:=by
      exact eta_fin_two A
    have th1 :(A * !![1, 1; 0, T / TA]) = !![A 0 0,A 0 0 + A 0 1 * T / TA;0,A 1 1 * T / TA] :=by
      rw [A_apply,Matrix.mul_fin_two,← A_apply]
      simp [mul_one,mul_zero,add_zero,h10',mul_div]
    rw [th1]
    simp
    have th2 : A 0 0 + A 0 1 * T / TA + -(TA / T * (A 1 1 * T / TA)) = 0 :=by
    {
      rw [add_neg_eq_iff_eq_add,zero_add,← hTA,mul_div_cancel_left₀]
      simp [mul_div_right_comm]
      rw [div_mul_comm]
      simp [div_eq_mul_inv]
      rw [mul_comm (A 1 1),mul_comm,← mul_assoc,← mul_assoc,← mul_assoc]
      rw [mul_inv_cancel₀,one_mul,mul_assoc,mul_inv_cancel₀,mul_one]
      rw [hT,add_sub_left_comm,sub_self,add_zero]
      apply h_sub_ne
      apply h01'
      apply h01'
    }
    have th3 : TA / T * (A 1 1 * T / TA) = A 1 1 :=by
    {
     simp [mul_div_right_comm]
     rw [div_mul_comm]
     simp [div_eq_mul_inv]
     rw [mul_comm (A 1 1),mul_comm,← mul_assoc,← mul_assoc,← mul_assoc]
     rw [mul_inv_cancel₀,one_mul,mul_assoc,mul_inv_cancel₀,mul_one]
     apply h_sub_ne
     apply h01'
    }
    rw [th2,th3]
    rw [Matrix.diagonal]
    ext i j
    fin_cases i
    fin_cases j
    · {rfl}
    · {rfl}
    · {
      simp
      fin_cases j <;> simp
    }
    }
  }
  · {
    let P : R → R →  Matrix (Fin 2) (Fin 2) R:= fun (x1 y2 : R) => ![![x1,0],![(A 1 0 * x1)/(A 0 0 -A 1 1) ,y2]]
    let P1 : Matrix (Fin 2) (Fin 2) R := !![1, 0; ((A 1 0)/(A 0 0 -A 1 1)), 1]
    let D : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![A 0 0, A 1 1]
    use P1
    use D
    constructor
    show D.IsDiag
    {
     simp [Matrix.isDiag_diagonal,D]
    }
    show  P1⁻¹ * A * P1= D
    {
    let P1inv  : Matrix (Fin 2) (Fin 2) R :=  !![1, 0;-((A 1 0) / ((A 0 0)- (A 1 1))),1]
    have hp : (P1inv) * (P1)= 1:=by
    {
      simp [P1inv,P1]
      apply Matrix.ext
      intros i j
      fin_cases i <;> fin_cases j
      · {rfl}
      · {rfl}
      · {rfl}
      · {rfl}
    }
    have Pinv : P1⁻¹ = P1inv := by
    {
      apply Matrix.inv_eq_left_inv hp
    }
    rw [Pinv]
    simp [P1,P1inv,D]
    set T := A 0 0 - A 1 1 with hT --修改为T
    set TA := A 1 0 with hTA --修改为TA
    have A_apply : A = !![A 0 0,A 0 1;A 1 0, A 1 1]:=by
      exact eta_fin_two A
    have th1 :(A * !![1, 0; TA / T, 1]) = !![A 0 0,0;A 1 0 + A 1 1 * TA / T,A 1 1] :=by
      rw [A_apply,Matrix.mul_fin_two,← A_apply]
      simp [h01,mul_div]
    rw [th1]
    simp
    have th1 :-(TA / T * A 0 0) + (A 1 0 + A 1 1 * TA / T) = 0 :=by
    {
      simp [div_eq_mul_inv,neg_add_eq_sub]
      rw [add_sub_right_comm,mul_assoc (A 1 1),mul_comm,sub_add,← mul_sub_right_distrib,← hT,mul_comm,mul_assoc,inv_mul_cancel₀,mul_one,← hTA,sub_self]
      apply h_sub_ne'

    }
    simp [th1,Matrix.diagonal]
    ext i j
    fin_cases i
    fin_cases j
    · {rfl}
    · {rfl}
    · {
      simp
      fin_cases j <;> simp
      }
    }
  }


def Acharpoly : ℚ[X] := ⟨⟨{0, 1,2}, Pi.single 0 3 - Pi.single 1 4 + Pi.single 2 1,
    by
    {
      intro a
      simp [Pi.single, Function.update_apply]
      apply Iff.intro
      · {
        intros h
        rcases h with (rfl | rfl | rfl) -- 直接分了三种情况
        <;> simp
        }
      · {
        intro h
        split_ifs at h <;> simp_all
        }
    }
    ⟩⟩
set_option diagnostics true
noncomputable def f : ℚ [X]:= (C 3 + C (-4) * X + X ^ 2)
#eval reprPrec Acharpoly 100 --(C 3 + C -4 * X + X ^ 2)
#eval Acharpoly.IsRoot 1 --true
end matrix2x2

section examplepoly
/-多项式-/
def p2 : ℕ[X] :=
  ⟨⟨{0, 1,2}, Pi.single 0 57 + Pi.single 2 22 + Pi.single 1 11,
    by intro; simp [Pi.single, Function.update_apply];tauto⟩⟩


example : reprStr p2 = "C 57 + C 11 * X + C 22 * X ^ 2" := by native_decide -- 多个空格就不行
example : (reprPrec p2 65).pretty = "(C 57 + C 11 * X + C 22 * X ^ 2)" := by native_decide
#eval reprPrec p2 100 -- (C 57 + C 11 * X + C 22 * X ^ 2)
#eval p2.eval 1 -- 79
#eval p2.IsRoot 1 --false
end examplepoly
set_option diagnostics true
#check Invertible
#check IsUnit
section diagonalization
/-1. nxn矩阵式可对角化的当且仅当它特征空间的维度之和等于n（当且仅当存在基of Rⁿ 组成A的特征向量)。
如果找到了这些基，那么可以构造一个矩阵P（这些基向量是列），P * A * P⁻¹ 就是一个对角矩阵。
其对角线条目是A的特征值-//-特征空间的维度指的是能够线性无关地生成特征空间的特征向量的最大数量。-/
/-问到底Invertible和IsUnit哪个表示矩阵可逆-/
-- LinearAlgebra.Eigenspace 文件夹中是特征值相关
/-可对角化矩阵-/

#check A.toLin'
#check (A.charpoly.eval 3  = 1)
#check Multiset
#check Polynomial
#check toLin' -- Basis n R M₁ → Basis m R M₂ → Matrix m n R ≃ₗ[R] M₁ →ₗ[R] M₂
/-特征-/
section characterization

-- def f : End R M :=
--   A.toLin_self
#check List.get
-- #check (Matrix.toLin).eigenspace μ -- 计算特征空间

/-特征向量线性无关，特征方程满足，特征向量构成的矩阵可逆,对角矩阵的对角元素是特征值-/



/-P * A * P⁻¹ 就是一个对角矩阵,且对角元素是A的特征值-/
-- ⨁ i : ι, K 其中ι 索引基
-- ι →ₒ K which means "functions from ι  to K with finite support"
-- basis B at a vector v and i:ι returns the component of v on the i-th basis vector
-- Basis ι K V 表示 type of bases indexed by a type ι of V as a K vector space is `Basis ι K V`
end characterization


end diagonalization
