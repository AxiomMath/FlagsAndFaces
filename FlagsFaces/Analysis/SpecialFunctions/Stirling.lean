module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# First-order logarithmic forms of Stirling's formula

Mathlib states Stirling's formula for the factorial itself. This file states what it gives for
`log n!`, up to an error that is small compared with `n`.

## Main statements

* `Stirling.tendsto_log_factorial_div_sub_log`: `log n! / n - log n` tends to `-1`.
* `Stirling.tendsto_log_factorial_mul_div_sub_mul_log`: `log (c * k)! / k - c * log k` tends to
  `c * log c - c`.
-/

public section

open Filter Topology
open scoped Nat

namespace Stirling

/-- The logarithmic form of Stirling's formula, to first order: `log n! / n - log n` tends to
`-1`. -/
theorem tendsto_log_factorial_div_sub_log :
    Tendsto (fun n : ℕ ↦ Real.log n ! / n - Real.log n) atTop (𝓝 (-1)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hseq : Tendsto (fun n : ℕ ↦ Real.log (stirlingSeq n)) atTop (𝓝 (Real.log √Real.pi)) :=
    tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsum := (((hseq.add_const (Real.log 2 / 2)).mul hinv).add (hlog.div_const 2)).sub_const 1
  rw [mul_zero, zero_div, add_zero, zero_sub] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := mod_cast hn
  rw [log_stirlingSeq_formula, Real.log_mul two_ne_zero hn',
    Real.log_div hn' (Real.exp_ne_zero 1), Real.log_exp]
  field

/-- Stirling's formula along the multiples of `c`: `log (c * k)! / k - c * log k` tends to
`c * log c - c`. For `c = 0` both sides are `0`, since `log 0 = 0` by convention. -/
theorem tendsto_log_factorial_mul_div_sub_mul_log (c : ℕ) :
    Tendsto (fun k : ℕ ↦ Real.log (c * k)! / k - c * Real.log k) atTop
      (𝓝 (c * Real.log c - c)) := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have hc' : (c : ℝ) ≠ 0 := mod_cast hc
  have hmul := ((tendsto_log_factorial_div_sub_log.comp
    (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hc))).const_mul (c : ℝ)).add_const
      (c * Real.log c)
  rw [mul_neg_one, neg_add_eq_sub] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := mod_cast hk
  rw [Function.comp_apply, id_eq, Nat.cast_mul, Real.log_mul hc' hk']
  field

end Stirling
