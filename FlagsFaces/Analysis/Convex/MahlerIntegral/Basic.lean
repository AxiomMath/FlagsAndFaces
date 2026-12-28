module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The Mahler integral of a function

Let `φ` be a real function on a real inner product space `E` with a measure, and let
`φ* y = sup_x (⟪x, y⟫ - φ x)` be its Legendre transform. The Mahler integral of `φ` is the integral
of `exp (-(φ x + φ* y))` over `E × E`. For the support function of a convex body it is, up to a
factorial, the product of the volumes of the body and of its polar.

The Legendre transform can be infinite. So this file does not define `φ*`, but the function
`exp (-φ*)` with values in `ℝ≥0∞`, as the infimum over `x` of `exp (φ x - ⟪x, y⟫)`. It is `0`
exactly where `φ*` is infinite. The Mahler integral is an integral in `ℝ≥0∞`, so that an infinite
one is not read as `0`.

The function `mahlerIntegrand` of `FlagsFaces.Analysis.Convex.MahlerIntegral.Contour` is not the
integrand of `mahlerIntegral`. It is the complex integrand of Berndtsson's contour integral. For
`φ` even and convex on `ℝᵈ`, with a gradient that is differentiable almost everywhere, `4⁻ᵈ` times
the absolute value of the integral of `mahlerIntegrand φ` is a lower bound for `mahlerIntegral φ`.

## Main definitions

* `expNegLegendre φ`: the function `exp (-φ*)`, with values in `ℝ≥0∞`.
* `mahlerIntegral φ`: the integral of `exp (-φ x) * exp (-φ* y)` over `E × E`.

## Main statements

* `ofReal_exp_mul_expNegLegendre`: a constant added to `φ` comes out of `exp (-φ*)` as a factor.
* `measurable_expNegLegendre`: the function `exp (-φ*)` is measurable, for every `φ`.
* `mahlerIntegral_eq_mul`: the Mahler integral is the product of the integrals of `exp (-φ)` and of
  `exp (-φ*)`, for every `φ`.
* `mahlerIntegral_le_ofReal_exp_mul`: if `φ ≤ ψ ≤ φ + c`, then the Mahler integral of `ψ` is at most
  `exp c` times that of `φ`.

## References

* B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman theorem*,
  arXiv:2008.00838v4
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `exp (-φ*)` with values in `ℝ≥0∞`, where `φ* y = sup_x (⟪x, y⟫ - φ x)` is the
Legendre transform of `φ`. It is written as the infimum over `x` of `exp (φ x - ⟪x, y⟫)`, which is
`0` exactly where `φ*` is infinite. -/
noncomputable def expNegLegendre (φ : E → ℝ) (y : E) : ℝ≥0∞ :=
  ⨅ x, ENNReal.ofReal (Real.exp (φ x - ⟪x, y⟫))

/-- The function `exp (-φ*)`, written out. -/
theorem expNegLegendre_apply (φ : E → ℝ) (y : E) :
    expNegLegendre φ y = ⨅ x, ENNReal.ofReal (Real.exp (φ x - ⟪x, y⟫)) := rfl

/-- Each point `x` gives an upper bound for `exp (-φ*)`. -/
theorem expNegLegendre_le (φ : E → ℝ) (x y : E) :
    expNegLegendre φ y ≤ ENNReal.ofReal (Real.exp (φ x - ⟪x, y⟫)) :=
  iInf_le _ x

/-- A lower bound for `exp (-φ* y)` is a common lower bound for all `exp (φ x - ⟪x, y⟫)`. -/
theorem le_expNegLegendre_iff {φ : E → ℝ} {y : E} {a : ℝ≥0∞} :
    a ≤ expNegLegendre φ y ↔ ∀ x, a ≤ ENNReal.ofReal (Real.exp (φ x - ⟪x, y⟫)) :=
  le_iInf_iff

/-- The function `exp (-φ*)` is monotone in `φ`. -/
@[gcongr]
theorem expNegLegendre_mono {φ ψ : E → ℝ} (h : φ ≤ ψ) (y : E) :
    expNegLegendre φ y ≤ expNegLegendre ψ y :=
  iInf_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (sub_le_sub_right (h x) _))

/-- A constant `c` added to `φ` comes out of `exp (-φ*)` as the factor `exp c`. -/
theorem ofReal_exp_mul_expNegLegendre (c : ℝ) (φ : E → ℝ) (y : E) :
    ENNReal.ofReal (Real.exp c) * expNegLegendre φ y = expNegLegendre (fun x ↦ φ x + c) y := by
  rw [expNegLegendre_apply, expNegLegendre_apply, ENNReal.mul_iInf_of_ne
    (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' ENNReal.ofReal_ne_top]
  refine iInf_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg c), ← Real.exp_add, add_sub_right_comm, add_comm c]

/-- The function `exp (-φ*)` is measurable for every `φ`: it is an infimum of continuous functions,
and so upper semicontinuous. -/
@[fun_prop]
theorem measurable_expNegLegendre [MeasurableSpace E] [OpensMeasurableSpace E] (φ : E → ℝ) :
    Measurable (expNegLegendre φ) := by
  refine (upperSemicontinuous_iInf fun x ↦ Continuous.upperSemicontinuous ?_).measurable
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

variable [MeasureSpace E]

/-- The Mahler integral of `φ`: the integral of `exp (-(φ x + φ* y))` over `E × E`, with values in
`ℝ≥0∞`, where `φ*` is the Legendre transform of `φ`. This is not the integral of the complex
function `mahlerIntegrand φ`; see the module docstring. -/
noncomputable def mahlerIntegral (φ : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : E × E, ENNReal.ofReal (Real.exp (-φ p.1)) * expNegLegendre φ p.2

/-- The Mahler integral, as an integral over `E × E`. -/
theorem mahlerIntegral_def (φ : E → ℝ) :
    mahlerIntegral φ =
      ∫⁻ p : E × E, ENNReal.ofReal (Real.exp (-φ p.1)) * expNegLegendre φ p.2 := rfl

/-- The lower integral of a product `f x * g y` is the product of the lower integrals, for every
`f`, when `g` is almost everywhere measurable and finite. In `MeasureTheory.lintegral_prod_mul` both
factors are almost everywhere measurable, and `g` may be infinite. -/
private theorem lintegral_prod_mul_of_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (f : α → ℝ≥0∞) {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg_top : ∀ᵐ y ∂ν, g y ≠ ∞) :
    ∫⁻ z, f z.1 * g z.2 ∂μ.prod ν = (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν := by
  apply le_antisymm
  · calc
      ∫⁻ z, f z.1 * g z.2 ∂μ.prod ν = ∫⁻ z, f z.2 * g z.1 ∂ν.prod μ :=
        (lintegral_prod_swap _).symm
      _ ≤ ∫⁻ y, ∫⁻ x, f x * g y ∂μ ∂ν := lintegral_prod_le _
      _ = ∫⁻ y, (∫⁻ x, f x ∂μ) * g y ∂ν :=
        lintegral_congr_ae (hg_top.mono fun y hy ↦ lintegral_mul_const' (g y) f hy)
      _ = (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν := lintegral_const_mul'' _ hg
  · obtain ⟨s, hs, hsf, hs_eq⟩ := exists_measurable_le_lintegral_eq (μ := μ) f
    rw [hs_eq, ← lintegral_prod_mul hs.aemeasurable hg]
    exact lintegral_mono fun z ↦ mul_le_mul_left (hsf z.1) (g z.2)

/-- The Mahler integral of `φ` is the product of the integrals of `exp (-φ)` and of `exp (-φ*)`.
The function `φ` need not be measurable. If it is not, the Mahler integral and the integral of
`exp (-φ)` are lower integrals: the supremum of the integrals of the measurable functions below the
integrand. -/
theorem mahlerIntegral_eq_mul [OpensMeasurableSpace E] [SFinite (volume : Measure E)] (φ : E → ℝ) :
    mahlerIntegral φ =
      (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x))) * ∫⁻ y, expNegLegendre φ y := by
  rw [mahlerIntegral_def, Measure.volume_eq_prod]
  exact lintegral_prod_mul_of_ne_top (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))
    (measurable_expNegLegendre φ).aemeasurable
    (.of_forall fun y ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (expNegLegendre_le φ 0 y))

/-- If `φ ≤ ψ ≤ φ + c`, then the Mahler integral of `ψ` is at most `exp c` times that of `φ`. -/
theorem mahlerIntegral_le_ofReal_exp_mul {φ ψ : E → ℝ} {c : ℝ} (h : ∀ x, φ x ≤ ψ x)
    (hc : ∀ x, ψ x ≤ φ x + c) :
    mahlerIntegral ψ ≤ ENNReal.ofReal (Real.exp c) * mahlerIntegral φ := by
  rw [mahlerIntegral_def, mahlerIntegral_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p ↦ ?_
  rw [mul_left_comm, ofReal_exp_mul_expNegLegendre c]
  gcongr
  exacts [h p.1, hc]
