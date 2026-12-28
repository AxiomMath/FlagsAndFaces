module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Analysis.Convex.MahlerIntegral.Basic
public import FlagsFaces.Analysis.InnerProductSpace.SupportFunction
import FlagsFaces.Analysis.Convex.Polar
import FlagsFaces.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Mahler integral of the support function of a convex body

For a symmetric convex body `K` in `ℝ ^ d`, this file proves that the Mahler integral of the support
function of `K` is `d! |K| |K°|`. This is the step that carries a lower bound for functions over to
a lower bound for the volume product of a convex body. The equality needs only one of the two
properties of `K`: it holds for every nonempty bounded convex set, and for every nonempty symmetric
one. For a bounded set it rests on the fact that `exp (-h*)`, for the Legendre transform `h*` of the
support function, is the indicator function of the closure of the set.

The file follows Remark 3 of Berndtsson's paper, and not the argument in Kuperberg's own paper.
The remark calls the step easy and leaves its details to another paper. The equality is the one
that those details come down to when the 1-homogeneous function of the remark is the support
function.

## Main statements

* `Convex.expNegLegendre_supportFunction`: for the support function `h` of a nonempty bounded convex
  set in a real inner product space and its Legendre transform `h*`, the function `exp (-h*)` is the
  indicator function of the closure.
* `Convex.mahlerIntegral_supportFunction_eq_factorial_mul`: the equality for a nonempty bounded
  convex set, and so for a symmetric convex body.
* `Convex.mahlerIntegral_supportFunction_eq_factorial_mul_of_neg_mem`: the equality for a nonempty
  symmetric convex set that need not be bounded.

## References

* B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman theorem*,
  arXiv:2008.00838v4, Section 2, Remark 3
-/

public section

open MeasureTheory
open scoped ENNReal Nat RealInnerProductSpace

/-- A point `y` outside the closure of a nonempty bounded convex set `s` is strictly separated from
`s` by the inner product with a vector `x`. The space need not be complete, so the closure of `s`
may have no point nearest to `y`. The proof takes for `x` the vector to `y` from a point of `s`
whose distance to `y` is close enough to the infimum. -/
private theorem Convex.exists_supportFunction_lt_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (hsb : Bornology.IsBounded s)
    (hsne : s.Nonempty) {y : E} (hy : y ∉ closure s) : ∃ x, supportFunction s x < ⟪x, y⟫ := by
  have hδ := (Metric.infDist_pos_iff_notMem_closure hsne).1 hy
  set δ := Metric.infDist y s
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ z ∈ s, ∀ v ∈ s, ‖z - v‖ ≤ D :=
    ⟨Metric.diam s + 1, by positivity, fun z hz v hv ↦ by
      linarith [dist_eq_norm z v, Metric.dist_le_diam_of_mem hsb hz hv]⟩
  obtain ⟨t, ht0, ht⟩ := exists_between (show 0 < min 1 (δ ^ 2 / D ^ 2) by positivity)
  obtain ⟨ht1, htD⟩ := lt_min_iff.1 ht
  rw [lt_div_iff₀ (by positivity)] at htD
  -- The point `v` of `s` is nearest to `y` up to an error of `t ^ 2 * D ^ 2` in the square.
  obtain ⟨v, hv, hvy⟩ := (Metric.infDist_lt_iff hsne).1
    ((Real.lt_sqrt hδ.le).2 (lt_add_of_pos_right (δ ^ 2) (show 0 < t ^ 2 * D ^ 2 by positivity)))
  rw [Real.lt_sqrt dist_nonneg, dist_eq_norm] at hvy
  have hδv : δ ^ 2 ≤ ‖y - v‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ hδ.le (Metric.infDist_le_dist_of_mem hv) 2
  refine ⟨y - v, (supportFunction_le (c := ⟪y - v, v⟫ + t * D ^ 2) hsne fun z hz ↦ ?_).trans_lt ?_⟩
  · -- Compare the distances from `y` to `v` and to the point `v + t • (z - v)` of `s`.
    have hδz := pow_le_pow_left₀ hδ.le (Metric.infDist_le_dist_of_mem
      (hs.add_smul_sub_mem hv hz ⟨ht0.le, ht1.le⟩)) 2
    rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hδz
    have hzv : t ^ 2 * ‖z - v‖ ^ 2 ≤ t ^ 2 * D ^ 2 := by
      gcongr
      exact hD z hz v hv
    have hle : ⟪y - v, z - v⟫ ≤ t * D ^ 2 := le_of_mul_le_mul_left (by linarith) ht0
    rw [inner_sub_right] at hle
    linarith
  · have hself := real_inner_self_eq_norm_sq (y - v)
    rw [inner_sub_right] at hself
    linarith

/-- For the support function `h` of a nonempty bounded convex set `s`, with Legendre transform
`h* y = sup_x (⟪x, y⟫ - h x)`, the function `exp (-h*)` is the indicator function of the closure of
`s`. It takes its values in `ℝ≥0∞`, because `h*` is infinite outside the closure. There a vector
that strictly separates `y` from `s`, scaled up, shows that the value of `exp (-h*)` at `y` is `0`.
The space need not be complete. -/
theorem Convex.expNegLegendre_supportFunction {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (hsb : Bornology.IsBounded s)
    (hsne : s.Nonempty) (y : E) :
    expNegLegendre (supportFunction s) y = (closure s).indicator 1 y := by
  by_cases hy : y ∈ closure s
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    refine le_antisymm ((expNegLegendre_le _ 0 y).trans_eq (by simp))
      (le_expNegLegendre_iff.2 fun x ↦ ?_)
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff, sub_nonneg]
    exact closure_minimal (fun z hz ↦ hsb.inner_le_supportFunction x hz)
      (isClosed_le (by fun_prop : Continuous fun z ↦ ⟪x, z⟫) continuous_const) hy
  · rw [Set.indicator_of_notMem hy, ← nonpos_iff_eq_zero]
    obtain ⟨x, hx⟩ := hs.exists_supportFunction_lt_inner hsb hsne hy
    have hlim : Filter.Tendsto
        (fun r : ℝ ↦ ENNReal.ofReal (Real.exp ((supportFunction s x - ⟪x, y⟫) * r)))
        Filter.atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hx)))
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with r hr
    refine (expNegLegendre_le _ (r • x) y).trans_eq ?_
    rw [supportFunction_smul_of_nonneg s hr, real_inner_smul_left, ← mul_sub, mul_comm]

/-- From functions to bodies (B. Berndtsson, *Complex integrals and Kuperberg's proof of the
Bourgain-Milman theorem*, arXiv:2008.00838v4, Remark 3, p. 6). For a nonempty bounded convex set `K`
in `ℝ ^ d` with support function `h` and polar `K°`, the Mahler integral of `h`, which is the
integral of `exp (-(h t + h* s))` over all `t` and `s`, is `d! |K| |K°|`. Here
`h* s = sup_x (⟪x, s⟫ - h x)` is the Legendre transform of `h`. The source has a symmetric convex
body `K`, which is a case of this: the set `K` need not be symmetric or closed, or have interior
points.

The boundedness of `K` cannot be dropped: for `K = [0, ∞)` in dimension `1` the supremum in `ℝ` that
defines `h` is `0` everywhere, by convention where it is not a true one. Then the left side is `0`
and the right side is `∞`. Boundedness can be replaced by symmetry; see
`Convex.mahlerIntegral_supportFunction_eq_factorial_mul_of_neg_mem`. -/
theorem Convex.mahlerIntegral_supportFunction_eq_factorial_mul {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (hKne : K.Nonempty) :
    mahlerIntegral (supportFunction K) =
      (d ! : ℝ≥0∞) * (volume K * volume (Convex.polarSet K)) := by
  have hmeas := hKb.continuous_supportFunction.aemeasurable (μ := volume)
  have hpolar : Convex.polarSet K = {x | supportFunction K x ≤ 1} := by
    ext y
    simp [Convex.mem_polarSet, hKb.supportFunction_le_iff hKne, real_inner_comm y]
  simp_rw [mahlerIntegral_eq_mul, hK.expNegLegendre_supportFunction hKb hKne]
  rw [lintegral_indicator_one isClosed_closure.measurableSet,
    measure_congr (closure_ae_eq_of_null_frontier (hK.addHaar_frontier volume)),
    lintegral_exp_neg_eq_factorial_mul volume hmeas
      fun r hr x ↦ supportFunction_smul_of_nonneg K hr.le x,
    finrank_euclideanSpace_fin, ← hpolar, mul_assoc, mul_comm (volume K)]

/-- The equality of `Convex.mahlerIntegral_supportFunction_eq_factorial_mul` for a nonempty convex
set `K = -K` in `ℝ ^ d` that need not be bounded or closed. The support function is a supremum in
`ℝ`, which is `0` by convention where the inner products are not bounded above. For an unbounded `K`
both sides are `0`. -/
theorem Convex.mahlerIntegral_supportFunction_eq_factorial_mul_of_neg_mem {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hKs : ∀ x ∈ K, -x ∈ K) :
    mahlerIntegral (supportFunction K) =
      (d ! : ℝ≥0∞) * (volume K * volume (Convex.polarSet K)) := by
  by_cases hKb : Bornology.IsBounded K
  · exact hK.mahlerIntegral_supportFunction_eq_factorial_mul hKb hKne
  -- The vectors at which the supremum is a true one form a proper subspace `L`.
  obtain ⟨L, hmem⟩ := exists_submodule_forall_mem_iff_bddAbove_range_inner hKs
  obtain ⟨x, hx⟩ : ∃ x, x ∉ L := by
    simpa [isBounded_iff_forall_bddAbove_range_inner, hmem] using hKb
  have hL : L ≠ ⊤ := fun h ↦ hx (h ▸ Submodule.mem_top)
  have hpolar : volume (Convex.polarSet K) = 0 := by
    refine measure_mono_null (fun y hy ↦ (hmem y).2 ⟨1, Set.forall_mem_range.2 fun s ↦ ?_⟩)
      (Measure.addHaar_submodule volume L hL)
    exact (real_inner_comm _ _).trans_le (Convex.mem_polarSet.1 hy s s.2)
  have hsup (t : ℝ) : supportFunction K (t • x) = 0 := by
    obtain rfl | ht := eq_or_ne t 0
    · simp
    · exact supportFunction_of_not_bddAbove fun h ↦ hx ((L.smul_mem_iff ht).1 ((hmem _).2 h))
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.zero_mem)
  have hae : ∀ᵐ s : EuclideanSpace ℝ (Fin d), ⟪x, s⟫ ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_submodule volume (ℝ ∙ x)ᗮ (by simpa using hx0))] with s hs h0
    exact hs (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h0)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) Filter.atTop
      (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  rw [hpolar, mul_zero, mul_zero, mahlerIntegral_def, Measure.volume_eq_prod]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae] with p hp
  refine mul_eq_zero_of_right _ (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun t ↦ ?_))
  refine (expNegLegendre_le _ ((t / ⟪x, p.2⟫) • x) _).trans_eq ?_
  rw [hsup, real_inner_smul_left, div_mul_cancel₀ _ hp, zero_sub]
