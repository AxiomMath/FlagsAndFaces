module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian integral over pairs of vectors

## Main statements

* `GaussianFourier.integral_rexp_neg_mul_sq_norm_add_sq_norm`: the integral of
  `exp (-b * (‖v‖ ^ 2 + ‖w‖ ^ 2))` over all pairs `(v, w)` of vectors of a finite-dimensional real
  inner product space.
-/

public section

open MeasureTheory
open scoped Real

/-- The Gaussian integral over `V × V`. The norm of `V × V` is the maximum norm, so this is not an
instance of `GaussianFourier.integral_rexp_neg_mul_sq_norm`. The exponent on the right is a natural
number, since the dimension of `V × V` is even. -/
theorem GaussianFourier.integral_rexp_neg_mul_sq_norm_add_sq_norm {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {b : ℝ} (hb : 0 < b) :
    ∫ p : V × V, Real.exp (-b * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) = (π / b) ^ Module.finrank ℝ V := by
  simp_rw [mul_add, Real.exp_add]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun v : V ↦ Real.exp (-b * ‖v‖ ^ 2))
    (fun v : V ↦ Real.exp (-b * ‖v‖ ^ 2)), integral_rexp_neg_mul_sq_norm hb,
    ← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]
