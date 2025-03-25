import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Matrix

def exampleMatrix : Matrix (Fin 2) (Fin 2) ℤ     :=
  !![1, 2;3, 4]

#eval det exampleMatrix
