module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The integral of a divergence

Let `F i` be finitely many integrable functions on a finite-dimensional real vector space with a
Haar measure, and let `v i` be directions. Then the sum of the derivatives of `F i` in the
directions `v i` has integral `0`. Mathlib's integration by parts gives this when each derivative is
integrable. Here only the sum of the derivatives need be integrable, and where it is not, the
statement holds by the convention that its integral is `0`.

The proof multiplies the sum by smooth cutoff functions that tend to `1` and whose derivatives tend
to `0` uniformly, integrates by parts, and passes to the limit.

## Main statements

* `exists_contDiff_hasCompactSupport_tendsto_one`: smooth cutoff functions `χ n` that tend to `1`,
  the derivative of `χ n` being at most `1 / (n + 1)` in norm.
* `integral_sum_eq_zero_of_hasLineDerivAt`: the integral of a divergence is `0`, in terms of line
  derivatives that are locally integrable.
* `integral_sum_fderiv_apply_eq_zero`: the integral of a divergence is `0`, for continuously
  differentiable functions.
-/

public section

open MeasureTheory
open Filter (Tendsto atTop)
open scoped ContDiff Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable (X) in
/-- On a finite-dimensional real normed space there are smooth functions `χ n` with compact support
and values in `[0, 1]` that tend to `1` at each point, and such that the derivative of `χ n` is at
most `1 / (n + 1)` in norm everywhere. -/
theorem exists_contDiff_hasCompactSupport_tendsto_one :
    ∃ χ : ℕ → X → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n p, χ n p ∈ Set.Icc 0 1) ∧ (∀ p, Tendsto (fun n ↦ χ n p) atTop (𝓝 1)) ∧
      ∀ n p, ‖fderiv ℝ (χ n) p‖ ≤ 1 / ((n : ℝ) + 1) := by
  let f : ContDiffBump (0 : X) := default
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the scaling factor `c n` is chosen so that `c n * C ≤ 1 / (n + 1)`
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) * (C + 1)⁻¹
  have hc (n : ℕ) : 0 < c n := by positivity
  refine ⟨fun n p ↦ f (c n • p), fun n ↦ hf.comp (contDiff_const_smul _),
    fun n ↦ f.hasCompactSupport.comp_smul (hc n).ne', fun n p ↦ ⟨f.nonneg, f.le_one⟩,
    fun p ↦ ?_, fun n p ↦ ?_⟩
  · have hscale : Tendsto (fun n ↦ c n • p) atTop (𝓝 0) := by
      simpa [c] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C + 1)⁻¹).smul_const p
    have hone : f 0 = 1 := f.one_of_mem_closedBall (by simp [f.rIn_pos.le])
    have hlim := (f.continuous.tendsto 0).comp hscale
    rwa [hone] at hlim
  · rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (hc n).le, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_one₀ (by positivity)]
    linarith [hC (c n • p)]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {ι : Type*}

/-- **The integral of a divergence is `0`**, in terms of line derivatives. If the functions `F i`
are integrable and have locally integrable derivatives `F' i` in the directions `v i`, then the sum
of the `F' i` has integral `0`. The sum need not be integrable: if it is not, its integral is `0` by
convention. -/
theorem integral_sum_eq_zero_of_hasLineDerivAt (s : Finset ι) {F F' : ι → X → G} {v : ι → X}
    (hF : ∀ i ∈ s, ∀ p, HasLineDerivAt ℝ (F i) (F' i p) p (v i))
    (hF' : ∀ i ∈ s, LocallyIntegrable (F' i) μ) (hint : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ p, ∑ i ∈ s, F' i p ∂μ = 0 := by
  by_contra hne
  have hsum := Integrable.of_integral_ne_zero hne
  obtain ⟨χ, hχ, hsupp, hmem, hlim, hderiv⟩ := exists_contDiff_hasCompactSupport_tendsto_one X
  have hloc (n : ℕ) (i : ι) (hi : i ∈ s) : Integrable (fun p ↦ χ n p • F' i p) μ :=
    (hF' i hi).integrable_smul_left_of_hasCompactSupport (hχ n).continuous (hsupp n)
  have hparts (i : ι) (hi : i ∈ s) :
      Tendsto (fun n ↦ ∫ p, χ n p • F' i p ∂μ) atTop (𝓝 0) := by
    have hbound (n : ℕ) :
        ‖∫ p, χ n p • F' i p ∂μ‖ ≤ 1 / ((n : ℝ) + 1) * ‖v i‖ * ∫ p, ‖F i p‖ ∂μ := by
      have hχ' : Continuous fun p ↦ fderiv ℝ (χ n) p (v i) :=
        ((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hFi := (hint i hi).locallyIntegrable
      have hibp : ∫ p, χ n p • F' i p ∂μ = -∫ p, fderiv ℝ (χ n) p (v i) • F i p ∂μ :=
        integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
          (B := ContinuousLinearMap.lsmul ℝ ℝ)
          (hFi.integrable_smul_left_of_hasCompactSupport hχ' ((hsupp n).fderiv_apply ℝ (v i)))
          (hloc n i hi)
          (hFi.integrable_smul_left_of_hasCompactSupport (hχ n).continuous (hsupp n))
          (fun p _ ↦ ((hχ n).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt (v i))
          (fun p _ ↦ hF i hi p)
      rw [hibp, norm_neg, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hint i hi).norm.const_mul _) (.of_forall fun p ↦ ?_)
      rw [norm_smul]
      gcongr
      exact ContinuousLinearMap.le_of_opNorm_le _ (hderiv n p) (v i)
    refine squeeze_zero_norm hbound ?_
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      ‖v i‖).mul_const (∫ p, ‖F i p‖ ∂μ)
  have hdom : Tendsto (fun n ↦ ∫ p, χ n p • ∑ i ∈ s, F' i p ∂μ) atTop
      (𝓝 (∫ p, ∑ i ∈ s, F' i p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (hχ n).continuous.aestronglyMeasurable.smul hsum.aestronglyMeasurable) hsum.norm
      (fun n ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hmem n p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmem n p).2
    · simpa using (hlim p).smul_const (∑ i ∈ s, F' i p)
  simp only [Finset.smul_sum, integral_finsetSum s (hloc _)] at hdom
  exact hne <| tendsto_nhds_unique hdom <| by simpa using tendsto_finsetSum s hparts

/-- **The integral of a divergence is `0`**, in terms of Fréchet derivatives. If the functions `F i`
are continuously differentiable and integrable, then the sum of their derivatives in the directions
`v i` has integral `0`. The sum need not be integrable: if it is not, its integral is `0` by
convention. -/
theorem integral_sum_fderiv_apply_eq_zero (s : Finset ι) {F : ι → X → G} {v : ι → X}
    (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) (hint : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ p, ∑ i ∈ s, fderiv ℝ (F i) p (v i) ∂μ = 0 :=
  integral_sum_eq_zero_of_hasLineDerivAt s
    (fun i hi p ↦ ((hF i hi).differentiable one_ne_zero p).hasFDerivAt.hasLineDerivAt (v i))
    (fun i hi ↦ (((hF i hi).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).locallyIntegrable) hint
