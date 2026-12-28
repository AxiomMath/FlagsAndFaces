module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Gamma function as a Lebesgue integral

This file supplements `Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean`, which writes the real
Gamma function as a Bochner integral (`Real.Gamma_eq_integral`).

## Main statements

* `Real.ofReal_Gamma_eq_lintegral`: Euler's integral for `Real.Gamma`, with values in `ℝ≥0∞`.
-/

public section

open MeasureTheory

/-- Euler's integral for the Gamma function at `s > 0`, as a Lebesgue integral with values in
`ℝ≥0∞`. -/
theorem Real.ofReal_Gamma_eq_lintegral {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.Gamma s) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) := by
  rw [Real.Gamma_eq_integral hs,
    ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hs)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.1 hx).le _)
