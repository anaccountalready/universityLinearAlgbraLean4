import Mathlib

example {t t': Type} (x : t) (h : t = t') (p : Π i : Type, i → Prop) (h' : p t x)
     : ∃ x', p t' x' := by
  rw [h] at x
  -- Here I don't get that p t' x is true, I can't use h' to prove my proposition.
  use x
  exact h'
