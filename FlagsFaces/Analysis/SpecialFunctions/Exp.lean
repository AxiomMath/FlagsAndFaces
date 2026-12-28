module

public import Mathlib.Analysis.Complex.Exponential

/-!
# A power times a decaying exponential

This file bounds the product of a power and a decaying exponential on the half-line `0 ≤ x` by an
explicit constant. Mathlib's `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` gives the limit of such
a product at infinity.

## Main statements

* `Real.pow_mul_exp_neg_mul_le`: `x ^ n * exp (-(b * x)) ≤ n! / b ^ n` for `0 < b` and `0 ≤ x`.
-/

public section

/-- A decaying exponential absorbs every power: for `0 < b` and `0 ≤ x`, the product
`x ^ n * exp (-(b * x))` is at most `n! / b ^ n`. -/
theorem Real.pow_mul_exp_neg_mul_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-(b * x)) ≤ n.factorial / b ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := b * x) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [Real.exp_neg, le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith
