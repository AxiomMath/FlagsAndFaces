module

public import Challenge.FlagsAndFaces
import FlagsFaces.Analysis.Calculus.Gradient
import FlagsFaces.Analysis.Convex.LogSumExp
import FlagsFaces.Analysis.Convex.MahlerIntegral.Body
import FlagsFaces.Analysis.Convex.MahlerIntegral.Deformation
import FlagsFaces.Analysis.Convex.MahlerIntegral.Pullback
import FlagsFaces.Analysis.Convex.Topology
import FlagsFaces.Analysis.InnerProductSpace.SupportFunction
import FlagsFaces.Analysis.SpecialFunctions.Gaussian.FourierTransform
import FlagsFaces.Geometry.Convex.Polytope.Face
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The lower bound for the volume product

This file proves the lower bound `vol(P) vol(P°) ≥ π ^ d / d!` for the product of the volumes of a
centrally symmetric convex `d`-polytope and of its polar.

The bound is due to G. Kuperberg. The proof here follows Berndtsson's paper (Theorem 2.1 and
Remark 3), and departs from the argument in Kuperberg's own paper. One step is not in Berndtsson's
paper: the approximation of the support function `h` of `P`. The paper smooths a general convex
function and takes two monotone limits. For a polytope `P = conv S` with `S` finite, this file uses
the functions `innerLogSumExp S τ`, that is `τ⁻¹ log (∑ s ∈ S, exp (τ ⟪s, x⟫))`. They are smooth and
convex, and they lie between `h` and `h + log |S| / τ`, so that one limit of numbers is left.

## Main statements

* `Convex.IsPolytope.pi_pow_div_factorial_le_volume_mul_volume_polarSet`: the lower bound, in every
  dimension `d`.
* `Convex.volumeProductLowerBound`: the lower bound as the target states it, for `d ≥ 1`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
* B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman theorem*,
  arXiv:2008.00838v4, Section 2, Theorem 2.1 and Remark 3
* G. Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, Geom. Funct. Anal. 18
  (2008), 870-892
-/

public section

open MeasureTheory
open scoped ENNReal Gradient Nat RealInnerProductSpace

/-- The contour integrand of `‖x‖ ^ 2 / 2` is `2 ^ d` times a Gaussian function. -/
private lemma mahlerIntegrand_norm_sq_div_two {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mahlerIntegrand (fun x ↦ ‖x‖ ^ 2 / 2) p =
      ((Real.exp (-(1 / 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) * 2 ^ d : ℝ) : ℂ) := by
  have hgrad : ∇ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) = fun x ↦ x :=
    gradient_eq hasGradientAt_norm_sq_div_two
  have hhess : mahlerHessian (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) p =
      (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext j k
    rw [mahlerHessian_apply, hgrad]
    simp [Matrix.one_apply, ← two_mul]
  have hsum : ∑ j, ((p.1 j : ℂ) + Complex.I * p.2 j) *
      mahlerCovector (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) p j =
      ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mahlerCovector_apply, hgrad]
    push_cast
    linear_combination (-(p.2 j : ℂ) ^ 2) * Complex.I_sq
  rw [mahlerIntegrand_apply, mahlerWeight_apply, hsum, hhess, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one]
  push_cast
  ring

/-- The lower bound `π ^ d` for the Mahler integral of `innerLogSumExp S τ`: Berndtsson's (2.3), the
deformation of the contour to that of `‖x‖ ^ 2 / 2`, and the Gaussian integral. -/
private lemma ofReal_pi_pow_le_mahlerIntegral_innerLogSumExp {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hSs : ∀ s ∈ S, -s ∈ S) {τ : ℝ} (hτ : 0 < τ)
    {r : ℝ} (hr : 0 < r)
    (hrS : ∀ x : EuclideanSpace ℝ (Fin d), ∃ s ∈ S, r * ‖x‖ ≤ ⟪s, x⟫) :
    ENNReal.ofReal (Real.pi ^ d) ≤ mahlerIntegral (innerLogSumExp S τ) := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_two_innerLogSumExp_le S τ
  have hint : ∫ p, mahlerIntegrand (innerLogSumExp S τ) p = (((4 * Real.pi) ^ d : ℝ) : ℂ) := by
    rw [integral_mahlerIntegrand_eq_integral_norm_sq_div_two contDiff_innerLogSumExp hM hr fun x ↦
      let ⟨_, hs, h⟩ := hrS x
      (sub_le_sub_right h _).trans (inner_sub_le_inner_gradient_innerLogSumExp hτ hs x)]
    simp_rw [mahlerIntegrand_norm_sq_div_two]
    rw [integral_complex_ofReal, integral_mul_const,
      GaussianFourier.integral_rexp_neg_mul_sq_norm_add_sq_norm one_half_pos,
      finrank_euclideanSpace_fin, ← mul_pow]
    congr 2
    ring
  refine le_of_eq_of_le ?_ ((convexOn_innerLogSumExp hτ.le).enorm_integral_mahlerIntegrand_le
    (innerLogSumExp_neg hSs)
    (.of_forall (contDiff_innerLogSumExp.differentiable_gradient (n := 2) le_rfl)))
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 4⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos four_pos, ENNReal.ofReal_ofNat]
  rw [hint, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), h4,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    inv_mul_cancel_left₀ four_ne_zero]

namespace Convex

/-- A symmetric polytope of full dimension contains a ball about `0`, so that its support function
is at least a positive multiple of the norm. -/
private lemma exists_pos_forall_mul_norm_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : S.Nonempty)
    (hdim : polytopeDim (convexHull ℝ S) = Module.finrank ℝ E)
    (hsymm : ∀ x ∈ convexHull ℝ S, -x ∈ convexHull ℝ S) :
    ∃ r > 0, ∀ x : E, ∃ s ∈ S, r * ‖x‖ ≤ ⟪s, x⟫ := by
  have hconv := convex_convexHull ℝ S
  have hspan : affineSpan ℝ (convexHull ℝ S) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ hS.convexHull]
    rw [polytopeDim] at hdim
    exact Submodule.eq_top_of_finrank_eq hdim
  have h0 := hconv.zero_mem_interior_of_neg_mem hsymm
    (hconv.interior_nonempty_iff_affineSpan_eq_top.2 hspan)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  exact ⟨r, hr, exists_mul_norm_le_inner_of_closedBall_subset hr.le hball⟩

variable {d : ℕ}

/-- The passage from the functions `innerLogSumExp S τ` to the polytope `conv S`: a lower bound for
all their Mahler integrals is a lower bound for `d! |conv S| |(conv S)°|`. -/
private lemma le_factorial_mul_volume_mul_volume_polarSet
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) {a : ℝ≥0∞}
    (ha : ∀ τ : ℝ, 0 < τ → a ≤ mahlerIntegral (innerLogSumExp S τ)) :
    a ≤ (d ! : ℝ≥0∞) * (volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) *
      volume (polarSet (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))) := by
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hKb : Bornology.IsBounded K := isBounded_convexHull.2 S.finite_toSet.isBounded
  have hKne : K.Nonempty := hS.to_set.convexHull
  have hbound (τ : ℝ) (hτ : 0 < τ) : a ≤ ENNReal.ofReal (Real.exp (Real.log S.card / τ)) *
      ((d ! : ℝ≥0∞) * (volume K * volume (polarSet K))) := by
    rw [← mahlerIntegral_supportFunction_eq_factorial_mul (convex_convexHull ℝ _) hKb hKne]
    refine (ha τ hτ).trans (mahlerIntegral_le_ofReal_exp_mul (fun x ↦ ?_) fun x ↦ ?_)
    · refine supportFunction_le hKne fun y hy ↦ ?_
      obtain ⟨s, hs, hle⟩ :=
        ((innerₛₗ ℝ x).convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hy
      rw [innerₛₗ_apply_apply, innerₛₗ_apply_apply, real_inner_comm s x] at hle
      exact hle.trans (inner_le_innerLogSumExp hτ hs x)
    · refine innerLogSumExp_le hS hτ fun s hs ↦ ?_
      rw [real_inner_comm]
      exact hKb.inner_le_supportFunction x (subset_convexHull ℝ _ hs)
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (Real.exp (Real.log S.card / τ)) *
      ((d ! : ℝ≥0∞) * (volume K * volume (polarSet K)))) Filter.atTop
      (nhds (1 * ((d ! : ℝ≥0∞) * (volume K * volume (polarSet K))))) := by
    refine ENNReal.Tendsto.mul_const ?_ (.inl one_ne_zero)
    simpa using ENNReal.tendsto_ofReal
      ((Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop Filter.tendsto_id))
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim ((Filter.eventually_gt_atTop 0).mono hbound)

/-- The lower bound for the volume product in every dimension `d`: for a convex polytope `P = -P` of
full dimension `d` in Euclidean space, `vol(P) vol(P°) ≥ π ^ d / d!`, where `P°` is the polar of `P`
about the origin. For `d = 0` both sides are `1`.

The proof follows B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman
theorem*, Theorem 2.1 (p. 2) and Remark 3 (p. 6), and departs from the argument in Kuperberg's
paper. One step is in neither paper: the support function of `P = conv S` is approximated by the
functions `τ⁻¹ log (∑ s ∈ S, exp (τ ⟪s, x⟫))`, in place of a mollifier and two monotone limits. -/
theorem IsPolytope.pi_pow_div_factorial_le_volume_mul_volume_polarSet
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) (hdim : polytopeDim P = d)
    (hneg : ∀ x ∈ P, -x ∈ P) :
    ENNReal.ofReal (Real.pi ^ d / (d ! : ℝ)) ≤ volume P * volume (polarSet P) := by
  obtain ⟨S, hS, hSs, rfl⟩ := hP.exists_finset_neg_mem_eq_convexHull hneg
  obtain ⟨r, hr, hrS⟩ := exists_pos_forall_mul_norm_le_inner hS.to_set
    (hdim.trans finrank_euclideanSpace_fin.symm) hneg
  have hle := le_factorial_mul_volume_mul_volume_polarSet hS fun τ hτ ↦
    ofReal_pi_pow_le_mahlerIntegral_innerLogSumExp hSs hτ hr hrS
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  exact ENNReal.div_le_of_le_mul' hle

end Convex

/-- **The lower bound for the volume product** (G. Kuperberg, *From the Mahler conjecture to Gauss
linking integrals*, Geom. Funct. Anal. 18 (2008), Corollary 1.6, as quoted in Bondarenko and
Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, proof of Corollary 1, p. 2): for a convex
polytope `P = -P` of full dimension `d ≥ 1` in Euclidean space, `vol(P) vol(P°) ≥ π ^ d / d!`, where
`P°` is the polar of `P` about the origin.

The proof, which does not follow Kuperberg's paper, is that of
`Convex.IsPolytope.pi_pow_div_factorial_le_volume_mul_volume_polarSet`. -/
theorem Convex.volumeProductLowerBound : Convex.VolumeProductLowerBound :=
  -- The hypothesis `1 ≤ d` is not needed, and is discarded here.
  fun _ _ _ hP hdim hneg ↦ hP.pi_pow_div_factorial_le_volume_mul_volume_polarSet hdim hneg
