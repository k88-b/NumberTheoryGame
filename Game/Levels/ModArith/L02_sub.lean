import GameApi
import Mathlib.Tactic
import Game.Levels.ModArith.L01_add

World "ModArith"
Level 2
Title "Subtracting Congruences"

Introduction "
Where addition goes, subtraction follows. If $a \\equiv b \\pmod m$ and $c \\equiv d \\pmod m$, then:
$$a - c \\equiv b - d \\pmod m$$

This rule is what lets us move terms from one side of a congruence to the other, just like in standard equations.
"

/-- Subtracting congruences modulo m. -/
Statement mod_sub (a b c d m : ℤ) (h1 : a ≡ b (mod m)) (h2 : c ≡ d (mod m)) : (a - c) ≡ (b - d) (mod m) := by
  unfold ModEq at *
  have h_eq : (a - c) - (b - d) = (a - b) * 1 + (c - d) * (-1) := by ring
  rw [h_eq]
  exact dvd_lin_comb_int m (a - b) (c - d) 1 (-1) h1 h2

Conclusion "
Nicely done! Subtraction is just addition in disguise, and modular arithmetic handles it effortlessly.
"
