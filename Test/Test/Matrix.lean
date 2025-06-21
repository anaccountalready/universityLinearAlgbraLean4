import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Init.Prelude
import Test.Basic
import Paperproof
/-!
# theorems of Matrix

## Main definitions

 - `elementary_row_switch`
 - `elementary_row_switch'`
 - `elementary_row_multiplication`
 - `elementary_row_addition`
 - `elementary_row_addition'`
 - `elementary_col_switch`
 - `elementary_col_multiplication`
 - `elementary_col_addition`

-/
--set_option trace.Meta.Tactic.simp.rewrite true -- 显示simp详细应用成功的信息
--set_option trace.Meta.Tactic.simp true --显示simp详细成功或者不成功的信息
--set_option linter.unusedSectionVars false -- 不显示未使用的东西
--set_option trace.Meta.Tactic.simp.rewrite true
namespace Matrix

--set_option trace.Meta.Tactic.simp.rewrite true
--#eval @Fin.succAbove 10 0 0 = @Fin.succAbove 10 0 1 -- ![ 1, 2, 3, 4, 5, 6, 7, 8, 10] 10个元素,跳过 0
def m1 : Matrix (Fin 3) (Fin 3) ℕ  := !![1,2,3;4,5,6;7,8,9]
def m2 : Matrix (Fin 3) (Fin 2) ℕ  := !![1,2;3,4;5,6]
-- #eval m1 * m2
variable {m n : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {R : Type v} [Field R]
/-
# elementaryOperations：
矩阵的初等变化
(1) 互换矩阵两行(列)的位置
(2) 用非零常数λ 乘矩阵的某行(列)
(3) 将矩阵某行(列)的γ倍加到矩阵的另一行(列)
以及对应单位矩阵的初等变化和相关属性
-/
section elementaryOperations

/-
## elementary_row_operations_defs : 初等行变化定义
定理参照：https://en.wikipedia.org/wiki/Elementary_matrix#Operations
-/
section elementary_row_operations_defs
/--交换两行-/
@[simp]
def elementary_row_switch (A : Matrix m n R) (i j : m ): Matrix m n R :=
  -- 构造新矩阵A'
  fun (r : m ) => if r = i then A j  else
                        if r = j then A i else
                        A r
/--use submatrix to define elementary_row_switch-/
def elementary_row_switch' (A : Matrix m n R) (i j : m ): Matrix m n R :=
  let σ := Equiv.swap i j
  -- id是自身到自身的映射
  A.submatrix σ id
#check Equiv.swap_apply_left

/--elementary_row_switch = elementary_row_switch'-/
def elementary_row_switch_eq_elementary_row_switch' (A : Matrix m n R) (i j : m ): elementary_row_switch A i j = elementary_row_switch' A i j := by
  apply Matrix.ext
  intros r c
  by_cases hr : r = i
  · {
    rw [elementary_row_switch, elementary_row_switch',Matrix.submatrix_apply (A) (Equiv.swap i j) id r _,hr,id_eq]
    subst hr
    rw [Equiv.swap_apply_left,if_pos rfl]
    }
  · {
    rw [elementary_row_switch, elementary_row_switch',Matrix.submatrix_apply (A) (Equiv.swap i j) id r _,id_eq]
    rw[if_neg hr]
    by_cases hj: r= j
    · {
      subst hj
      rw[Equiv.swap_apply_right,if_pos rfl]
      }
    · {
      rw [if_neg hj,Equiv.swap_apply_of_ne_of_ne hr hj]
      }
    }


-- def A:  Matrix (Fin 3) (Fin 3) ℕ:= elementary_row_switch (A:=m1) (i:=0) (j:=1)
-- #eval A --交换0，1行后的位置
/-- 用非零常数x 乘矩阵的某行-/
def elementary_row_multiplication (A : Matrix (m) (n) R) (i :m) (x : R ) (hx : x ≠ 0) : Matrix ( m) ( n) R :=
  fun (r :  m) => if r=i then x • A r else A r

/-- 将矩阵i行的x倍加到矩阵的j行上-/
def elementary_row_addition (A : Matrix ( m) ( n) R) (i j :  m) (x : R) (hij : i ≠ j) : Matrix ( m) ( n) R :=
  fun (r :  m) => if r = j then x • A i + A j else A r

/--use updateRow to define elementary_row_addition-/
def elementary_row_addition' (A : Matrix ( m) ( n) R) (i j :  m) (x : R) (hij : i ≠ j) : Matrix ( m) ( n) R :=
  A.updateRow j (x • A i + A j )
end elementary_row_operations_defs
/--elementary_roe_addition = elementary_row_addition'-/
def elementary_row_addition_eq_elementary_row_addition' (A : Matrix ( m) ( n) R) (i j :  m) (x : R) (hij : i ≠ j) : elementary_row_addition A i j x hij = elementary_row_addition' A i j x hij := by
  apply Matrix.ext
  intros r c
  simp only [elementary_row_addition, elementary_row_addition', Matrix.updateRow_apply]
  by_cases h: r = j
  · {
    repeat rw[if_pos h]
    }
  · {
    repeat rw[if_neg h]
    }

/-
## elementary_col_operations : 初等列变化定义
-/
section elementary_col_operations_defs
/-- 交换两列-/
def elementary_col_switch (A : Matrix ( m) ( n) R) (i j :  n ): Matrix ( m) ( n) R :=
  fun (r :  m)(c :  n) => if c=i then A r j else
                              if c=j then A r i else
                              A r c

/-- 用非零常数x 乘矩阵的某列-/
def elementary_col_multiplication (A : Matrix ( m) ( n) R) (i :  n) (x : R) (hx : x ≠ 0) : Matrix ( m) ( n) R :=
  fun (r :  m)(c :  n) => if c = i then x • A r c else A r c

/-- 将矩阵i列的x倍加到矩阵的j列上-/
def elementary_col_addition (A : Matrix ( m) ( n) R) (i j :  n) (x : R)(hij : i ≠ j) : Matrix ( m) ( n) R :=
  fun (r :  m)(c :  n) => if c = j then x • A r i + A r j else A r c



end elementary_col_operations_defs
-- !![4, 5, 6; 1, 2, 3; 7, 8, 9]

/-
## elementary_row_col_operations_relation : 初等行变换与初等列变换的关系
-/
section elementary_row_col_operations_relation

/--elementary_col_switch = (A.transpose).elementary_row_switch.transpose -/
theorem elementary_col_switch_eq_transpose_elementary_row_switch_transpose (A : Matrix m n R)(i j :  n): elementary_col_switch A i j =  (elementary_row_switch A.transpose i j).transpose := by
  apply Matrix.ext
  intros r c
  simp only [elementary_col_switch, elementary_row_switch, Matrix.transpose_apply]
  by_cases h: c = i
  · {
    simp[if_pos h,transpose_apply]
    }
  · {
    simp [if_neg h]
    by_cases hj: c = j
    · {
      simp[if_pos hj,transpose_apply]
      }
    · {
      simp[if_neg hj]
      }
    }
end elementary_row_col_operations_relation

/-
## elementaryMatrix : 单位矩阵经过初等变化后的矩阵
-/
section elementaryMatrixs

#check Matrix.one
#check Matrix.diagonal_one
variable (n R)
/-- 单位矩阵E-/
def identity_matrix  : Matrix ( n) ( n) R := Matrix.diagonal fun _ : n => (1: R)

variable (i j : n)
-- typeclass instance problem is stuck, it is often due to metavariables CommRing ?m.820出现这种的原因是因为无法正确推断隐式参数的类型，简单修复办法将隐式参数改为显示参数
def row_switch : Matrix ( n) ( n) R := elementary_row_switch (A:= identity_matrix n R) (i:= i) (j :=j)
def col_switch : Matrix ( n) ( n) R := elementary_col_switch (A:= identity_matrix n R) (i:= i) (j :=j)
def row_multiplication  (x : R)(hx : x ≠ 0): Matrix ( n) ( n) R := elementary_row_multiplication (A:= identity_matrix n R) (i:= i) (x :=x) (hx := hx)
def col_multiplication  (x : R)(hx : x ≠ 0): Matrix ( n) ( n) R := elementary_col_multiplication (A:= identity_matrix n R) (i:= i) (x :=x) (hx := hx)
def row_addition (hij : i ≠ j) (x : R): Matrix ( n) ( n) R := elementary_row_addition (A:= identity_matrix n R) (i:= i) (j :=j) (x :=x) (hij := hij)
def col_addition (hij : i ≠ j) (x : R): Matrix ( n) ( n) R :=elementary_col_addition (A:= identity_matrix n R) (i:= i) (j :=j) (x :=x) (hij := hij)

end elementaryMatrixs


/-
## elementary_operations_Eq_left_or_right_mul ：对矩阵A= a i j(mxn)实施某一初等行(列)变换，其结果等于左(右)乘一个相应的m阶(n 阶)初等矩阵
-/
section elementary_operations_Eq_left_or_right_mul
lemma elementary_row_switch_eq_of_left_mul_elementaryMatrix_row_switch (A : Matrix ( m) ( n) R)(i j :  m ):
  elementary_row_switch A i j = (row_switch  _ _ i j) * A:= by
  apply Matrix.ext
  intro r
  simp only [row_switch,elementary_row_switch, identity_matrix, Matrix.mul_apply]
  by_cases hr : r = i
  {
    subst hr
    rw [diagonal]
    simp
  }
  {
    simp[hr,diagonal]
    by_cases hr' : r = j
    {
      subst hr'
      simp
    }
    {
      simp[hr']
    }
  }
/--use row_transpose-/
lemma elementary_col_switch_eq_of_right_mul_elementaryMatrix_col_switch (A : Matrix ( m) ( n) R)(i j :  n ):
  elementary_col_switch A i j = A * (col_switch _  _ i j ) := by
  simp only [elementary_col_switch_eq_transpose_elementary_row_switch_transpose,col_switch]
  simp only [elementary_row_switch_eq_of_left_mul_elementaryMatrix_row_switch]
  simp only [Matrix.transpose_mul,transpose_transpose]
  congr
  rw [identity_matrix,diagonal_one, Matrix.one_mul]

lemma elementary_row_addtion_eq_of_left_mul_elementaryMatrix_row_mul (A : Matrix m n R)(i j :  m )(x : R)(hij : i ≠ j):
  elementary_row_addition A i j x hij = (row_addition _ _ i j hij x ) * A :=by
  -- 使用矩阵的逐元素比较
  apply Matrix.ext
  intro r

  -- 展开右边
  simp only [row_addition,elementary_row_addition, identity_matrix, Matrix.mul_apply]

  --  r = j 和 r ≠ j
  by_cases hr : r = j
  {
    -- 如果 r = j
    subst hr
    rw [diagonal]
    -- 此处的sum_add_distrib有很大作用
    simp [add_mul,Finset.sum_add_distrib]

  }
  {
    -- 如果 r ≠ j
    simp [hr,diagonal]
  }

lemma elementary_col_addtion_eq_of_right_mul_elementaryMatrix_col_mul (A : Matrix ( m) ( n) R)(i j :  n )(x : R)(hij : i ≠ j):
  elementary_col_addition A i j x hij = A * (col_addition _ _ i j hij x ) :=by
  apply Matrix.ext
  intro r c
   -- 展开右边
  simp only [col_addition,elementary_col_addition, identity_matrix, Matrix.mul_apply]

  --  r = j 和 r ≠ j
  by_cases hc : c = j
  {
    -- 如果 r = j
    subst hc
    rw [diagonal]
    -- 此处的sum_add_distrib有很大作用
    simp [Finset.sum_add_distrib,mul_add]
    rw[mul_comm]
  }
  {
    -- 如果 r ≠ j
    simp [hc,diagonal]
  }
lemma elementary_row_multiplication_eq_of_left_mul_elementaryMatrix_row_multiplication (A : Matrix ( m) ( n) R)(i:  m )(x : R)(hx : x ≠ 0):
  elementary_row_multiplication A i x hx = (row_multiplication _ _ i x hx) * A := by
  apply Matrix.ext
  intro r
  simp only [row_multiplication,elementary_row_multiplication, identity_matrix, Matrix.mul_apply]
  by_cases hr : r = i
  {
    subst hr
    rw [diagonal,if_pos,if_pos]
    simp
    · rfl
    · rfl
  }
  {
    simp[hr,diagonal]
  }
lemma elementary_col_multiplication_eq_of_right_mul_elementaryMatrix_col_multiplication (A : Matrix ( m) ( n) R)(i:  n )(x : R)(hx : x ≠ 0):
  elementary_col_multiplication A i x hx = A * (col_multiplication _ _ i x hx) := by
  apply Matrix.ext
  intro r c
  simp only [col_multiplication,elementary_col_multiplication, identity_matrix, Matrix.mul_apply]
  by_cases hr : c = i
  {
    subst hr
    rw [diagonal,if_pos]
    simp
    rw[mul_comm]
    rfl
  }
  {
    simp[hr,diagonal]
  }
end elementary_operations_Eq_left_or_right_mul
/-
## elementary_row_operations_properties: 初等行变化的相关性质
-/
section elementary_row_operations_properties
/--交换行的交换律-/
lemma elementary_row_switch_comm (A : Matrix m n R) (i j : m):
  elementary_row_switch A i j = elementary_row_switch A j i :=by
  rw [← Matrix.ext_iff]
  intro r c
  simp [elementary_row_switch]
  by_cases hr : r = i
  · {
    by_cases hj : r = j
    · {
      simp only[if_pos hr,if_pos hj]
      rw[hr.symm,hj.symm]
      }
    · {
      simp only [if_pos hr,if_neg hj]
      }
    }
  · {
    repeat rw[if_neg hr]
    }

  -- cases r with
  -- | i => sorry
  -- | j => sorry
  -- | _ => sorry

/--两次对相同两行交换矩阵不变-/
theorem elementary_row_switch_involutive (A : Matrix m n R) (i j: m) :
  elementary_row_switch (elementary_row_switch A i j ) i j = A := by
  rw[← Matrix.ext_iff]-- 两个矩阵相等 ↔ 两个矩阵元素相等
  intro r c
  simp [elementary_row_switch]
  by_cases hr : r = i
  · {
      rw[if_pos hr]
      by_cases hj' : j = i
      · rw[if_pos hj',hr,hj']
      · rw[if_neg hj',hr]
    }
  · {
      rw[if_neg hr]
      by_cases hr' : r = j
      · rw[if_pos hr',hr']
      · rw[if_neg hr',if_neg hr,if_neg hr']
    }
/--交换一次不同行后行列式符号取反-/
lemma det_elementary_row_switch_eq_of_neg_det(A : Matrix n n R) (i j : n)(hij : i ≠ j): (elementary_row_switch A i j).det  = -A.det :=by
  rw[elementary_row_switch_eq_of_left_mul_elementaryMatrix_row_switch,row_switch,elementary_row_switch_eq_elementary_row_switch']
  rw[identity_matrix,diagonal_one,elementary_row_switch']
  rw[det_mul]
  rw[det_permute,Equiv.Perm.sign_swap]
  rw[det_one]
  simp only[Units.val_neg, Units.val_one,Int.cast_neg,Int.cast_one,mul_one,neg_mul,one_mul]
  exact hij

/-
Field : CommRing + 每个非零元素都有乘法逆元（最强结构）
CommRing：要求加法乘法都有比较强的结合性和交换性，有零和单位元，每个非零元素不需要有乘法逆元 （结构更全面）
GroupWithZero ：最基本，只要求加法形成阿贝尔群，乘法的定义较弱
-/
set_option diagnostics true
/--乘m,再乘1/m 行变化后与原矩阵相等
类型匹配问题解决：https://leanprover.zulipchat.com/#narrow/channel/113489-new-members/topic/inv_ne_zero.20type.20mismatch/with/505860844
找tactic要找[]中类型一致的
-/
lemma elementary_row_multiplication_involutive' (A : Matrix m n R) (i : m) (x :R) (hx: x ≠ 0): elementary_row_multiplication (elementary_row_multiplication A i x hx) i x⁻¹ (inv_ne_zero hx) = A := by
  unfold elementary_row_multiplication
  apply Matrix.ext
  intro r c
  by_cases hr: r = i
  · {
    subst hr
    simp [if_pos]
    rw[← mul_assoc (x⁻¹) (x) (A r c)]
    rw [inv_mul_cancel₀ hx,one_mul]
    }
  · {
    simp [if_neg hr]
    }
/-- 两次elementary_row_addition变化，原矩阵不变：A i = A i + x* (A j) + (-x) * A j -/
lemma elementary_row_addition_involutive' (A : Matrix m n R) (i j : m)(hij : i ≠ j) (x : R) : elementary_row_addition (elementary_row_addition A i j x hij) i j (-x) hij= A := by
  unfold elementary_row_addition
  apply Matrix.ext
  intro r c
  by_cases hr: r = j
  · {
    simp only [if_pos hr,if_neg hij,if_true,neg_smul,neg_add_cancel_left]
    rw [hr]
    }
  · {
    rw[if_neg hr,if_neg _]
    exact hr
    }

end elementary_row_operations_properties
/-
## elementary_col_operations_properties: 初等列变化的相关性质
-/
section elementary_col_operations_properties


end elementary_col_operations_properties
/-
## row_operations_eleMatrix_properties: 单位矩阵进行初等行变化的属性
-/
section row_operations_eleMatrix_properties
/-
### row_switch_properties ： 交换两行的基本属性
-/
section row_switch_properties

/-定理：T is matrix after exchanging the i-th row and j-th row of E: 认为主要在于替换，和定义合适（就可以用Mathlib的部分函数简单证明）
 -- T⁻¹ = T
  `row_switch_inv_eq_row_switch`：
  {
    `row_switch_inv` :
    {
      `elementary_row_switch_eq_of_left_mul_elementaryMatrix_row_switch`
      `elementary_row_switch_involutive`：elementary row switch (elementary row switch A i j) i j = A
    }
  }
 -- det(T* A)= -det(A)
  `det_row_switch_mul`:
  {
    `det_row_switch`: det(T) = -1
    {
      `det_elementary_row_switch_eq_of_neg_det` : det(elementary_row_switch A i j) = -det A
    }
  }
-/

/--
  `row_switch_inv`:证明思路参考"https://github.com/leanprover-community/mathlib4/pull/21018/files#diff-55877c03909102e43a7bda70760941799eea597bd59b25ffbad2a906dac032ec"
  step1 : 根据初等行变化等于左乘单位矩阵替换，(row_switch _ i j) * A = elementary_row_switch A i j 替换为行变化,=> (row_switch _ i j).elementary_row_switch i j = 1
  step2 :替换row_switch为elementary_row_switch 1 i j
  step3 :证明对相同两行进行elementary_row_switch两次，还是原矩阵
  ！多看能替换的要替换
-/
theorem row_switch_inv : (row_switch n _ i j) * (row_switch n R i j) = (1: Matrix n n R) := by
  rw [← elementary_row_switch_eq_of_left_mul_elementaryMatrix_row_switch,row_switch,elementary_row_switch_involutive]
  exact diagonal_one
#check Invertible
/--初等行交换后单位矩阵的逆是本身-/
theorem row_switch_inv_eq_row_switch (i j: n): (row_switch n R i j )⁻¹ = row_switch n R i j:= by
  apply Matrix.inv_eq_left_inv
  exact row_switch_inv
#check det_permute'
#check det_one

variable ( n )
--set_option trace.Meta.Tactic.simp.rewrite true
/--
 det （T）= -1

 问题解决：https://leanprover.zulipchat.com/#narrow/channel/113489-new-members/topic/.E2.9C.94.20ask.20for.20help.20to.20prove.20det.28Ti.2Cj.29.3D.E2.88.921

 !!: i≠ j
-/
lemma det_row_switch  (i j : n) (hij : i ≠ j): Matrix.det (row_switch n R i j) = -1 := by
  rw[row_switch]
  rw[det_elementary_row_switch_eq_of_neg_det (A := identity_matrix n R) (hij:= hij)]
  rw[identity_matrix,diagonal_one,det_one]

/--
  det(T* A)= -det(A)
-/
theorem det_row_switch_mul (i j : n) (hij : i ≠ j) (A : Matrix n n R): Matrix.det (row_switch n R i j * A) = -Matrix.det A := by
  rw[det_mul,det_row_switch n i j hij,neg_one_mul]

/-TODO : Tᵢ,ⱼ = Dᵢ(-1)Lᵢ,ⱼ(-1)Lⱼ,ᵢ(1)Lᵢ,ⱼ(-1)-/

end row_switch_properties
/-
### row_multiplication_properties: Dᵢ(m)的性质，Dᵢ(m) = diagonal (fun r => if r = i then m else 1)
-/
section row_multiplication_properties
/-
定理梳理：Dᵢ(m) = diagonal (fun r => if r = i then m else 1)
-- Dᵢ(m)⁻¹ = Dᵢ(1/m)
`row_multiplication_inv`:
{
  `elementary_row_multiplication_eq_of_left_mul_elementaryMatrix_row_multiplication`替换为行变化:
  `elementary_row_multiplication_involutive' `：乘m后乘m⁻¹，等于原矩阵
}

-- Dᵢ(m) is a diagonal matrix
`row_multiplication_is_diagonal`

-- det(Dᵢ(m)* A) = m*A
`det_row_multiplication_mul`:
{
  `det_row_multiplication` : det(Dᵢ(m)) = m
}
--
-/
/--Dᵢ(m)⁻¹ = Dᵢ(1/m)-/
theorem row_multiplication_inv (i : n) (x :R )(hx : x≠ 0): (row_multiplication n R i x hx)* (row_multiplication n R i (x⁻¹) (inv_ne_zero hx)) = 1:= by
  rw [Matrix.mul_eq_one_comm]
  rw [← elementary_row_multiplication_eq_of_left_mul_elementaryMatrix_row_multiplication,row_multiplication,identity_matrix,diagonal_one]
  rw [elementary_row_multiplication_involutive' (A:= 1) (i:= i) (x:= x) (hx:= hx)]

/-- Dᵢ(m) is a diagonal matrix-/
theorem row_multiplication_is_diagonal (i : n) (x :R )(hx : x≠ 0): (row_multiplication n R i x hx) = diagonal (fun r => if r = i then x else 1) := by
  apply Matrix.ext
  intros r c
  rw [row_multiplication,elementary_row_multiplication,identity_matrix]
  rw [diagonal_apply]
  by_cases h : r = i
  · {
    subst h
    rw [if_pos]
    by_cases h' : r = c
    · {
      rw [if_pos,h',diagonal_one,Pi.smul_apply,if_pos,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      rfl
      exact h'
      }
    · {
      rw [if_neg,diagonal_one]
      rw [Pi.smul_apply,smul_eq_mul]
      rw [Matrix.one_apply_ne h',mul_zero]
      exact h'
      }
    rfl
    }
  · {
    simp only [if_neg h]
    rw [diagonal_one]
    by_cases h': r = c
    · {
      rw [if_pos,h',Matrix.one_apply_eq]
      exact h'
      }
    · {
      rw [if_neg h',Matrix.one_apply_ne h']
      }
    }

/-- det(Dᵢ(m)) = m-/
theorem det_row_multiplication (i : n) (x :R )(hx : x≠ 0): Matrix.det (row_multiplication n R i x hx) = x:= by
  rw [row_multiplication_is_diagonal,det_diagonal,Finset.prod_ite_eq']
  show (if i ∈ Finset.univ then x else 1) = x
  {
    rw [if_pos (Finset.mem_univ i)]
  }

/--det(Dᵢ(m)* A) = m*A -/
theorem det_row_multiplication_mul (i : n) (x :R )(hx : x≠ 0) (A : Matrix n n R): Matrix.det (row_multiplication n R i x hx * A) = x * Matrix.det A := by
  rw [det_mul,det_row_multiplication]

end row_multiplication_properties
/-
### row_addition_properties: Lᵢ,ⱼ(m)的性质
-/
section row_addition_properties
/-Lᵢⱼ(m) = updateRow (1) j (m • 1 i + 1 j)
-- Lᵢⱼ(m)⁻¹ = Lᵢⱼ(-m)
`row_addition_inv`:
{
  `elementary_row_addition_involutive'` :A i = A i + x* (A j) + (-x) * A j
}

-- det(Lᵢⱼ(m)* A) = det(A)
`det_row_addition_mul`:
{
  `det_row_addition`: det(Lᵢⱼ(m)) = 1
}
-/
/--Lᵢⱼ(m)⁻¹ = Lᵢⱼ(-m)-/
theorem row_addition_inv (i j : n) (x :R )(hij: i ≠ j): (row_addition n R i j hij x )* (row_addition n R i j hij (-x)) = 1:= by
  rw [Matrix.mul_eq_one_comm]
  rw [← elementary_row_addtion_eq_of_left_mul_elementaryMatrix_row_mul,row_addition,identity_matrix,diagonal_one]
  rw [(elementary_row_addition_involutive' (A:= 1) (i:= i) (j:= j) (hij:= hij) (x:= x))]
#check det_updateRow_add --拆分矩阵计算det

/--det(Lᵢⱼ(m)) = 1-/
theorem det_row_addition (i j : n) (x :R )(hij: i ≠ j): Matrix.det (row_addition n R i j hij x) = 1:= by
  rw [row_addition,identity_matrix,diagonal_one]
  rw[elementary_row_addition_eq_elementary_row_addition']
  unfold elementary_row_addition'
  --det_updateRow_add
  rw [det_updateRow_add (M:=1) (j:= j) (u:= (x • (1: Matrix n n R) i)) (v:= (1:Matrix n n R) j)]
  rw [det_updateRow_smul,updateRow_eq_self,det_one]
  -- 看看refine
  refine add_eq_of_eq_sub ?_
  rw[sub_self]
  rw [det_eq_zero_of_column_eq_zero j]
  show x * 0 = 0
  {
    rw [mul_zero]
  }
  intro r
  show (updateRow 1 j ((1:Matrix n n R) i) r j) = 0
  {
    rw [updateRow_apply]
    by_cases h : r = j
    · {
      rw [if_pos h, Matrix.one_apply_ne hij]
      }
    · {
      rw [if_neg h,Matrix.one_apply_ne h]
      }
  }
/--det(Lᵢⱼ(m)* A) = det(A)-/
theorem det_row_addition_mul (i j : n) (x :R )(hij: i ≠ j) (A : Matrix n n R): Matrix.det (row_addition n R i j hij x * A) = Matrix.det A := by
  rw [det_mul,det_row_addition,one_mul]

end row_addition_properties
end row_operations_eleMatrix_properties

/-
## col_operations_eleMatrix_properties: 单位矩阵进行初等列变化的属性
-/
section col_operations_eleMatrix_properties
/-
### col_switch_properties ： 交换两列的基本属性
-/
section col_switch_properties
/-定理：
`col_switch_inv_eq_col_switch` :
{
  `col_switch_inv`:{
    `elementary_col_switch_eq_transpose_elementary_row_switch_transpose`
  }
}
-/
/--`col_switch_inv`:利用行交换变化的转置证明-/
theorem col_switch_inv : (col_switch n _ i j) * (col_switch n R i j) = (1: Matrix n n R) := by
  rw [← elementary_col_switch_eq_of_right_mul_elementaryMatrix_col_switch,col_switch]
  simp only [elementary_col_switch_eq_transpose_elementary_row_switch_transpose]
  rw [Matrix.transpose_transpose]
  rw [identity_matrix,diagonal_one,Matrix.transpose_one]
  rw [elementary_row_switch_involutive,transpose_one]

/--初等列交换后单位矩阵的逆是本身-/
theorem col_switch_inv_eq_col_switch (i j: n): (col_switch n R i j )⁻¹ = col_switch n R i j:= by
  apply Matrix.inv_eq_left_inv
  exact col_switch_inv

end col_switch_properties
end col_operations_eleMatrix_properties

end elementaryOperations

/-
# rowReducedMatrices : reduced row echelon form (row canonical form)
reduced row echelon form需要满足的条件：
1. row echelon form(1. 零行在最下面，2. 每一行的pivot[leading entry,the left-most nonzero entry]位于上一行pivot的右侧,这两个条件暗示了在leading coefficient下的列元素都是零)
2. 非零行的第一个元素是 1（leading one）
3. 包含leading one 的列其余元素都是0
如果前两个条件已经验证，则最后一个条件等价于包含leading one的列再leading one前的所有元素为0
一个矩阵可能又多种echelon form，但是只有一种reduced echelon form
对简化阶梯形式矩阵进行列交换
![![I,X]
  ![0,0]],I为单位矩阵，I的维度j就是矩阵的秩,X(j x (n-j))
-/
#check m1 1
#eval m1.elementary_row_switch 0 1
def m1' : Matrix (Fin 3) (Fin 3) ℚ  := ![![-9,-8,-7 ],![-6,-5,-4],![10,2,1]]
-- 返回绝对值最大值的下标
#eval List.argmax (fun i => abs (m1' i 2)) (List.range' (start:=0 ) (len:= 3) (step:=1))-- some 0

section rowReducedMatrices
/--列中绝对值最大的行索引-/
/-
LinearOrderedField: 是表示线性有序域的类型类,这些类型需要满足线性有序域的所有公理（加法乘法封闭性和序关系兼容性），可以用于有理数，实数，浮点数
问题解决： https://leanprover.zulipchat.com/#narrow/channel/113489-new-members/topic/.60List.2Eargmax.60.20how.20to.20construct.20a.20list.20of.20Fintype/with/507016559
-/
def index_col_max_abs_arg [LinearOrderedField R] [LinearOrder m] (A : Matrix m n R) (i : m) (j : n) :Option m :=
  --List.argmax (f := fun i => abs (A i j)) (l := (Finset.univ.sort (· ≤ ·)).filter ) -- l = [i,...,m]
  List.argmax (f := fun i => abs (A i j)) (l := (Finset.filter (fun ti => ti ≥ i) (Finset.univ : Finset m)).sort (· ≤ ·)) -- l = [i,...,m]

-- ⊕ 在Lean中表示并集，连接两个不同类型，用inl和inr访问
-- E + 只有一个非零元素(自定义)的矩阵
def m' : Matrix (Fin 2) (Fin 2) ℚ  := Matrix.transvection 0 1 1
#eval m' -- !![1,1;0,1]
#eval Finset.filter (fun i => i > 0 ) (Finset.univ : Finset (Fin 3)) -- {1}

-- (Fintype.card n) -- Fintype 转Nat
def is_rowEchelonForm (A : Matrix m n R): Prop :=  sorry
def is_rowReducedMatrix (A : Matrix m n R) : Prop := sorry

end rowReducedMatrices
end Matrix
