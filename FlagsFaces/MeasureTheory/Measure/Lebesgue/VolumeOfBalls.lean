module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import FlagsFaces.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The integral of `exp (-g)` for a positively homogeneous function `g`

This file supplements `Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean`. There
`MeasureTheory.measure_lt_one_eq_integral_div_gamma` computes the measure of `{x | g x < 1}` from an
integral of `exp (-g x ^ p)` for a function `g` that defines a norm. Here `g` is any almost
everywhere measurable function with `g (r • x) = r * g x` for `r > 0`, which need be neither even,
nor subadditive, nor nonnegative; the exponent `p` is `1`, and the integral takes its values in
`ℝ≥0∞`.

## Main statements

* `MeasureTheory.lintegral_exp_neg_eq_factorial_mul`: the integral of `exp (-g)` is `n!` times the
  measure of `{x | g x ≤ 1}`, where `n` is the dimension of the space.
-/

public section

open Module
open scoped ENNReal Nat Pointwise

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ}

/-- If an almost everywhere measurable function `g` on a real normed space of finite dimension `n`
is positively homogeneous, then the integral of `exp (-g)` against an additive Haar measure is `n!`
times the measure of `{x | g x ≤ 1}`. Where `g` is negative on a set of positive measure, both sides
are `∞`. -/
theorem lintegral_exp_neg_eq_factorial_mul (hg : AEMeasurable g μ)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = r * g x) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-g x)) ∂μ = ((finrank ℝ E)! : ℝ≥0∞) * μ {x | g x ≤ 1} := by
  by_cases hN : μ {x | g x < 0} = 0
  · -- Write `exp (-g x)` as the integral of `exp (-s)` over `s ≥ g x` and exchange the integrals.
    have hexp (a : ℝ) : ENNReal.ofReal (Real.exp (-a)) =
        ∫⁻ s, (Set.Ici a).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) s := by
      rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
          (.of_forall fun s ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi]
    have hinner (s : ℝ) :
        ∫⁻ x, (Set.Ici (g x)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) s ∂μ =
          ENNReal.ofReal (Real.exp (-s)) * μ {x | g x ≤ s} := by
      rw [← lintegral_indicator_const₀ (nullMeasurableSet_le hg aemeasurable_const)]
      exact lintegral_congr fun x ↦ by simp [Set.indicator_apply]
    have hmeas : AEMeasurable (Function.uncurry fun x s ↦
        (Set.Ici (g x)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) s) (μ.prod volume) :=
      AEMeasurable.indicator₀ (f := fun p : E × ℝ ↦ ENNReal.ofReal (Real.exp (-p.2)))
        (by fun_prop) (nullMeasurableSet_le hg.comp_fst measurable_snd.aemeasurable)
    -- The sublevel sets at positive levels are multiples of `{x | g x ≤ 1}`.
    have hscale {s : ℝ} (hs : 0 < s) :
        μ {x | g x ≤ s} = ENNReal.ofReal (s ^ finrank ℝ E) * μ {x | g x ≤ 1} := by
      have hset : {x | g x ≤ s} = s • {x | g x ≤ 1} := by
        ext x
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          hsmul _ (inv_pos.2 hs), inv_mul_le_one₀ hs]
      rw [hset, Measure.addHaar_smul_of_nonneg μ hs.le]
    have hfactorial : ((finrank ℝ E)! : ℝ≥0∞) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * s ^ finrank ℝ E) := by
      simpa [Real.Gamma_nat_eq_factorial] using
        Real.ofReal_Gamma_eq_lintegral (Nat.cast_add_one_pos (finrank ℝ E))
    rw [lintegral_congr fun x ↦ hexp (g x), lintegral_lintegral_swap hmeas,
      hfactorial, ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with s hs0
    rw [hinner]
    obtain hs | hs := hs0.lt_or_gt
    · have hzero : μ {x | g x ≤ s} = 0 :=
        measure_mono_null (fun x (hx : g x ≤ s) ↦ hx.trans_lt hs) hN
      rw [Set.indicator_of_notMem (Set.notMem_Ioi.2 hs.le), hzero, mul_zero]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hs), hscale hs, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  · -- The set `{x | g x < 0}` is invariant under scaling, so that its measure is `∞`.
    have hE : finrank ℝ E ≠ 0 := fun h ↦ by
      have hsub : Subsingleton E := finrank_zero_iff.1 h
      have h0 (x : E) : g x = 0 := by
        have h2 := hsmul 2 two_pos x
        rw [Subsingleton.elim ((2 : ℝ) • x) x] at h2
        linarith
      exact hN (by simp [h0])
    have hset : {x | g x < 0} = (2 : ℝ) • {x | g x < 0} := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        hsmul _ (inv_pos.2 two_pos), ← smul_eq_mul, smul_neg_iff_of_pos_left (inv_pos.2 two_pos)]
    have htop : μ {x | g x < 0} = ∞ := by
      by_contra hfin
      have hμ := congrArg μ hset
      rw [Measure.addHaar_smul_of_nonneg μ zero_le_two, eq_comm, ENNReal.mul_eq_right hN hfin,
        ENNReal.ofReal_eq_one] at hμ
      exact (one_lt_pow₀ one_lt_two hE).ne' hμ
    have hle : μ {x | g x ≤ 1} = ∞ :=
      measure_mono_top (fun x (hx : g x < 0) ↦ hx.le.trans zero_le_one) htop
    have hge : μ {x | 1 ≤ ENNReal.ofReal (Real.exp (-g x))} = ∞ :=
      measure_mono_top (fun x (hx : g x < 0) ↦ by simpa using hx.le) htop
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hg.neg.exp.ennreal_ofReal 1
    simp only [Pi.neg_apply, one_mul, hge, top_le_iff] at hmarkov
    rw [hle, ENNReal.mul_top (by positivity), hmarkov]

end MeasureTheory
