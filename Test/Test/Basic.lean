import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Basic
def le_of_ge {a b : Nat} (h : a ≥ b) : b ≤ a := by linarith

#check one_ne_zero
end Basic
