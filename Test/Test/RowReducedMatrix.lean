import Test.Matrix
import Test.RankOfASystemOfLinearEquations
import Test.GaussianElimination
import Paperproof
section rowEchelonForm
universe v
variable {R: Type v}
#check add_lt_of_lt_sub_right
def isRowEchelonForm {m n : ℕ } [LinearOrderedField R] (A : Matrix (Fin m) (Fin n) R): Prop :=
  ∃ f : Fin m → ℕ , -- 当前行第一个非零元的列索引
   (∀ i j, A i j ≠ (0 : R) → f i ≤ j.val) -- 主元为第一个非零元素
   ∧
   (∀ i : Fin m,(h : i.val < m -1) → f i < f (Fin.mk (i + 1) (Nat.succ_lt_of_lt_pred h)) ∨ f i = n) --主元列索引是严格递增的

def isRowReducedForm {m n : ℕ } [LinearOrderedField R] (A : Matrix (Fin m) (Fin n) R): Prop :=
  isRowEchelonForm A ∧
  (∀ i ,∃ j, A i j = 1 ∧ ∀ k < j, A i k =0) -- 第一个非零主元为1
  ∧
  (∀ i j , A i j = 1 → ∀ k ≠  i, A k j = 0) -- 主元所在列其他元素为0
#check Matrix.row_echelon_form_from_Gaussian_eli
lemma rowEchelonFormOfGaussJordanEli_isRowEchelonForm {m n : ℕ }[ Inhabited R] [LinearOrderedField R] (hm : m>0) (hn : n > 0)(A : Matrix (Fin m) (Fin n) R):
  isRowEchelonForm (Matrix.row_echelon_form_from_Gaussian_eli hm hn A) :=
    sorry
lemma rowReducedFormOfGaussianEli_isRowReducedForm {m n : ℕ }[ Inhabited R] [LinearOrderedField R] (hm : m>0) (hn : n > 0)(A : Matrix (Fin m) (Fin n) R):
  isRowReducedForm (Matrix.reduced_echelon_form_from_GaussJordan_eli hm hn A) :=by
  let rowReduceA := Matrix.reduced_echelon_form_from_GaussJordan_eli hm hn A
  sorry

end rowEchelonForm
