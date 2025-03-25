import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
namespace Matrix
section diagonalization
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R : Type v} [Field R]
open Matrix
set_option diagnostics true
/-可对角化矩阵-/
def diagonalizable (A : Matrix n n R) := ∃ (P : Matrix n n R) , Matrix.IsDiag (P * A * P⁻¹)

/-特征-/
section characterization
/-1. nxn矩阵式可对角化的当且仅当它特征空间的维度等于n（当且仅当存在基of Fⁿ 组成A的特征向量）
如果找到了这些基，那么可以构造一个矩阵P（这些基向量是列），P * A * P⁻¹ 就是一个对角矩阵。
其对角线条目是A的特征值，P矩阵式A的模态矩阵-/

end characterization


end diagonalization
end Matrix
