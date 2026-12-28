module

public import FlagsFaces.Analysis.Convex.MahlerIntegral.Basic
public import FlagsFaces.Analysis.Convex.MahlerIntegral.Contour
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.Determinant
import FlagsFaces.Analysis.Convex.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The pull-back of the Mahler integral to the contour

Let `φ` be a strictly convex function on `ℝᵈ` with Legendre transform `φ*`. Berndtsson pulls the
integral of `exp (-(φ(t) + φ*(s)))` over `ℝᵈ × ℝᵈ` back to the contour `ξ = ∇φ(x)`, `η = ∇φ(y)` by
the map `t = (x + y) / 2`, `s = (ξ - η) / 2`. This file defines that map in the coordinates `x, y`
of the contour. It proves that the map is injective, computes its Jacobian determinant, and proves
the lower bound for the integral which follows. Strict convexity is not needed for the bound: for
`φ` convex, the map is injective on the pairs of points at which `φ` is differentiable and the
determinant is not zero.

The file follows Berndtsson's paper. It departs from the argument in Kuperberg's own paper, which
works with Gauss linking integrals. The differential forms of Berndtsson's Lemma 2.3 and of (2.3)
are written in the coordinates `x, y`, by Remark 1 of that paper.

## Main definitions

* `mahlerMap φ`: the map `(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)`.

## Main statements

* `StrictConvexOn.injective_mahlerMap`: the map is injective.
* `StrictConvexOn.injOn_mahlerMap`: without differentiability of `φ`, the map is injective on the
  pairs of points at which `φ` is differentiable.
* `ConvexOn.injOn_mahlerMap`: for `φ` convex, the map is injective on the pairs of points at which
  `φ` is differentiable and `det (φ''(x) + φ''(y))` is not zero.
* `hasFDerivAt_mahlerMap`: the derivative of the map.
* `det_fderiv_mahlerMap`: its Jacobian determinant is `(-4)⁻ᵈ det (φ''(x) + φ''(y))`.
* `ConvexOn.enorm_integral_mahlerIntegrand_le`: the lower bound for the Mahler integral, for `φ`
  even and convex with a gradient that is differentiable almost everywhere.

## References

* B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman theorem*,
  arXiv:2008.00838v4
-/

public section

open MeasureTheory
open scoped ENNReal Gradient RealInnerProductSpace

variable {d : ℕ}

/-- The map `(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)` of `ℝᵈ × ℝᵈ` to itself. It is the map
`t = (x + y) / 2`, `s = (ξ - η) / 2` of Berndtsson's paper (p. 2) on the contour `ξ = ∇φ(x)`,
`η = ∇φ(y)`, read in the coordinates `x, y`: the contour is a graph over them. -/
@[expose]
noncomputable def mahlerMap (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ((1 / 2 : ℝ) • (p.1 + p.2), (1 / 2 : ℝ) • (∇ φ p.1 - ∇ φ p.2))

/-- The value of the map at a point. -/
theorem mahlerMap_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mahlerMap φ p = ((1 / 2 : ℝ) • (p.1 + p.2), (1 / 2 : ℝ) • (∇ φ p.1 - ∇ φ p.2)) := rfl

/-- Two points with the same image differ by `(v, -v)` for some `v`, and the gradients at their
first coordinates differ by the same vector as those at their second coordinates. -/
private theorem sub_eq_of_mahlerMap_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h : mahlerMap φ p = mahlerMap φ q) :
    q.2 - p.2 = -(q.1 - p.1) ∧ ∇ φ q.2 - ∇ φ p.2 = ∇ φ q.1 - ∇ φ p.1 := by
  simp only [mahlerMap_apply, Prod.mk.injEq] at h
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hadd : p.1 + p.2 = q.1 + q.2 := smul_right_injective _ hhalf h.1
  have hsub : ∇ φ p.1 - ∇ φ p.2 = ∇ φ q.1 - ∇ φ q.2 := smul_right_injective _ hhalf h.2
  constructor
  · linear_combination (norm := module) -hadd
  · linear_combination (norm := module) hsub

/-- For `φ` strictly convex on `ℝᵈ`, the map `(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)` is
injective on the pairs of points at which `φ` is differentiable. -/
theorem StrictConvexOn.injOn_mahlerMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) :
    Set.InjOn (mahlerMap φ) ({x | DifferentiableAt ℝ φ x} ×ˢ {x | DifferentiableAt ℝ φ x}) := by
  rintro p ⟨hp₁, hp₂⟩ q ⟨hq₁, hq₂⟩ hpq
  obtain ⟨hvec, hgrad⟩ := sub_eq_of_mahlerMap_eq hpq
  have hfst : p.1 = q.1 := by
    by_contra hne
    have hx := hφ.inner_gradient_sub_pos (Set.mem_univ _) (Set.mem_univ _) hq₁ hp₁ (Ne.symm hne)
    have hy := hφ.convexOn.inner_gradient_sub_nonneg (Set.mem_univ _) (Set.mem_univ _) hq₂ hp₂
    rw [hvec, hgrad, inner_neg_right] at hy
    linarith
  exact Prod.ext hfst (by simpa [hfst, sub_eq_zero, eq_comm] using hvec)

/-- For `φ` convex on `ℝᵈ`, the map `(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)` is injective on
the pairs of points at which `φ` is differentiable and the determinant of `φ''(x) + φ''(y)` is not
zero. -/
theorem ConvexOn.injOn_mahlerMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) :
    Set.InjOn (mahlerMap φ) {p | DifferentiableAt ℝ φ p.1 ∧ DifferentiableAt ℝ φ p.2 ∧
      (mahlerHessian φ p).det ≠ 0} := by
  rintro p ⟨hp₁, hp₂, hdet⟩ q ⟨hq₁, hq₂, -⟩ hpq
  obtain ⟨hvec, hgrad⟩ := sub_eq_of_mahlerMap_eq hpq
  have hx := hφ.inner_gradient_sub_nonneg (Set.mem_univ _) (Set.mem_univ _) hq₁ hp₁
  have hy := hφ.inner_gradient_sub_nonneg (Set.mem_univ _) (Set.mem_univ _) hq₂ hp₂
  have hneg : ⟪∇ φ q.2 - ∇ φ p.2, q.2 - p.2⟫ = -⟪∇ φ q.1 - ∇ φ p.1, q.1 - p.1⟫ := by
    rw [hvec, hgrad, inner_neg_right]
  -- Both inner products are `0`, so `q.1 - p.1` lies in the kernel of both second derivatives.
  have hx₀ := hφ.fderiv_gradient_apply_sub_eq_zero_of_inner_nonpos Filter.univ_mem
    (Set.mem_univ _) hp₁ hq₁ (by linarith)
  have hy₀ := hφ.fderiv_gradient_apply_sub_eq_zero_of_inner_nonpos Filter.univ_mem
    (Set.mem_univ _) hp₂ hq₂ (by linarith)
  rw [hvec, map_neg, neg_eq_zero] at hy₀
  have hker := Matrix.eq_zero_of_mulVec_eq_zero hdet (v := (q.1 - p.1).ofLp) (by
    rw [mahlerHessian_mulVec, hx₀, hy₀, add_zero, WithLp.ofLp_zero])
  have hfst : q.1 - p.1 = 0 := (WithLp.ofLp_eq_zero 2).1 hker
  rw [hfst, neg_zero] at hvec
  exact Prod.ext (sub_eq_zero.1 hfst).symm (sub_eq_zero.1 hvec).symm

/-- **Injectivity of the map** (B. Berndtsson, *Complex integrals and Kuperberg's proof of the
Bourgain-Milman theorem*, Lemma 2.2, first sentence, p. 2): for `φ` differentiable and strictly
convex on `ℝᵈ`, the map `(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)` is injective. The second
sentence of the lemma, on surjectivity, is not stated. -/
theorem StrictConvexOn.injective_mahlerMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    Function.Injective (mahlerMap φ) :=
  fun _ _ hpq ↦ hφ.injOn_mahlerMap ⟨hdiff _, hdiff _⟩ ⟨hdiff _, hdiff _⟩ hpq

/-- The derivative of the map `(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)` where the gradient `∇φ`
is differentiable at `x` and at `y`. -/
theorem hasFDerivAt_mahlerMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hx : DifferentiableAt ℝ (∇ φ) p.1) (hy : DifferentiableAt ℝ (∇ φ) p.2) :
    HasFDerivAt (mahlerMap φ)
      (.prod ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _))
        ((1 / 2 : ℝ) • (fderiv ℝ (∇ φ) p.1 ∘L ContinuousLinearMap.fst ℝ _ _ -
          fderiv ℝ (∇ φ) p.2 ∘L ContinuousLinearMap.snd ℝ _ _))) p := by
  rw [funext (mahlerMap_apply φ)]
  exact ((hasFDerivAt_fst.add hasFDerivAt_snd).const_smul (1 / 2 : ℝ)).prodMk
    (((hx.hasFDerivAt.comp p hasFDerivAt_fst).sub
      (hy.hasFDerivAt.comp p hasFDerivAt_snd)).const_smul (1 / 2 : ℝ))

/-- **The Jacobian determinant of the map** (B. Berndtsson, *Complex integrals and Kuperberg's
proof of the Bourgain-Milman theorem*, Lemma 2.3, p. 3: `π*(dt ds) = (-2)⁻ᵈ a_d Ω`): where the
gradient `∇φ` is differentiable at `x` and at `y`, the determinant of the derivative of the map
`(x, y) ↦ ((x + y) / 2, (∇φ(x) - ∇φ(y)) / 2)` at `(x, y)` is `(-4)⁻ᵈ det (φ''(x) + φ''(y))`.

This is the lemma of the paper in the coordinates `x, y`. The pull-back of `dt ds` by a map is its
Jacobian determinant times `dx dy`. By Remark 1 of the paper (p. 6),
`ω = (1 / 2) ∑ⱼₖ (φⱼₖ(x) + φⱼₖ(y)) dxⱼ ∧ dyₖ` on the contour. Hence
`Ω = ωᵈ / d! = 2⁻ᵈ a_d det (φ''(x) + φ''(y)) dx dy`, where the sign `a_d = (-1) ^ (d (d - 1) / 2)`
comes from the order of the factors in `dx dy = dx₁ ∧ ⋯ ∧ dx_d ∧ dy₁ ∧ ⋯ ∧ dy_d`. As `a_d² = 1`, the
right side `(-2)⁻ᵈ a_d Ω` is `(-2)⁻ᵈ 2⁻ᵈ det (φ''(x) + φ''(y)) dx dy`. -/
theorem det_fderiv_mahlerMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hx : DifferentiableAt ℝ (∇ φ) p.1) (hy : DifferentiableAt ℝ (∇ φ) p.2) :
    (fderiv ℝ (mahlerMap φ) p).det = (-4 : ℝ)⁻¹ ^ d * (mahlerHessian φ p).det := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A := LinearMap.toMatrix b b (fderiv ℝ (∇ φ) p.1)
  let B := LinearMap.toMatrix b b (fderiv ℝ (∇ φ) p.2)
  have hmatrix : LinearMap.toMatrix (b.prod b) (b.prod b) (fderiv ℝ (mahlerMap φ) p) =
      (1 / 2 : ℝ) • Matrix.fromBlocks 1 1 A (-B) := by
    rw [(hasFDerivAt_mahlerMap p hx hy).fderiv]
    ext (i | i) (j | j) <;>
      simp [A, B, b, LinearMap.toMatrix_apply, Matrix.one_apply]
  have hsum : -B - A * 1 = -mahlerHessian φ p := by
    ext i j
    simp [A, B, b, LinearMap.toMatrix_apply, mahlerHessian_apply, sub_eq_add_neg]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (b.prod b), hmatrix, Matrix.det_smul,
    Matrix.det_fromBlocks_one₁₁, hsum, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin,
    ← two_mul, pow_mul, ← mul_assoc, ← mul_pow]
  norm_num

/-- The determinant of `φ''(x) + φ''(y)` is a measurable function of `(x, y)`, for every `φ`. -/
theorem measurable_det_mahlerHessian (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable fun p ↦ (mahlerHessian φ p).det := by
  have hentry (j k : Fin d) : Measurable fun p ↦ mahlerHessian φ p j k := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (∇ φ) (EuclideanSpace.single k 1))
    simp only [mahlerHessian_apply]
    exact (h.comp measurable_fst).add (h.comp measurable_snd)
  simp only [Matrix.det_apply]
  fun_prop

/-- The pointwise bound behind Berndtsson's (2.3): with `t = (x + y) / 2` and `s = (ξ - η) / 2`,
the absolute value of `exp (-(z · ζ̄) / 2)` is at most `exp (-φ(t)) exp (-φ*(s))`. -/
private theorem ConvexOn.enorm_mahlerWeight_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (heven : Function.Even φ)
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp₁ : DifferentiableAt ℝ φ p.1) (hp₂ : DifferentiableAt ℝ φ p.2) :
    ‖mahlerWeight φ p‖ₑ ≤ ENNReal.ofReal (Real.exp (-φ (mahlerMap φ p).1)) *
      expNegLegendre φ (mahlerMap φ p).2 := by
  rw [← ofReal_norm, norm_mahlerWeight, ofReal_exp_mul_expNegLegendre, le_expNegLegendre_iff]
  refine fun z ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hmid := hφ.2 (Set.mem_univ p.1) (Set.mem_univ p.2) one_half_pos.le one_half_pos.le
    (add_halves (1 : ℝ))
  have hx := hφ.add_inner_gradient_le (Set.mem_univ _) (Set.mem_univ z) hp₁
  have hy := hφ.add_inner_gradient_le (Set.mem_univ _) (Set.mem_univ (-z)) hp₂
  rw [heven z] at hy
  simp only [mahlerMap_apply, smul_add, inner_sub_right, real_inner_smul_right, inner_neg_right,
    smul_eq_mul, real_inner_comm z] at hmid hx hy ⊢
  linarith

/-- The change of variables behind Berndtsson's (2.3): for `φ` convex with a gradient that is
differentiable almost everywhere, the integral of `f ∘ mahlerMap φ` against the absolute value of
the Jacobian determinant of `mahlerMap φ` is at most the integral of `f`. The integrand on the left
is `0` where the determinant is, and the map is injective elsewhere. -/
private theorem ConvexOn.lintegral_enorm_det_mul_comp_mahlerMap_le
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hgrad : ∀ᵐ x, DifferentiableAt ℝ (∇ φ) x)
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ p, (4 : ℝ≥0∞)⁻¹ ^ d * ‖(mahlerHessian φ p).det‖ₑ * f (mahlerMap φ p) ≤ ∫⁻ q, f q := by
  have hhaar : (volume : Measure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let G := {x | DifferentiableAt ℝ (∇ φ) x}
  -- The integrand on the left is `0` almost everywhere outside `S`.
  let S := G ×ˢ G ∩ {p | (mahlerHessian φ p).det ≠ 0}
  have hS : MeasurableSet S := by
    refine ((measurableSet_of_differentiableAt ℝ (∇ φ)).prod
      (measurableSet_of_differentiableAt ℝ (∇ φ))).inter ?_
    exact (measurable_det_mahlerHessian φ) (measurableSet_singleton 0).compl
  have hGae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∈ G ×ˢ G := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgrad,
      Measure.quasiMeasurePreserving_snd.ae hgrad] with p hp₁ hp₂ using ⟨hp₁, hp₂⟩
  have hdiff {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) : DifferentiableAt ℝ φ x :=
    hφ.differentiableAt_of_continuousAt_gradient Filter.univ_mem (DifferentiableAt.continuousAt hx)
  have hinj : Set.InjOn (mahlerMap φ) S := by
    refine hφ.injOn_mahlerMap.mono fun p hp ↦ ?_
    exact ⟨hdiff hp.1.1, hdiff hp.1.2, hp.2⟩
  have hdet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hp : p ∈ G ×ˢ G) :
      (4 : ℝ≥0∞)⁻¹ ^ d * ‖(mahlerHessian φ p).det‖ₑ =
        ENNReal.ofReal |(fderiv ℝ (mahlerMap φ) p).det| := by
    rw [det_fderiv_mahlerMap p hp.1 hp.2, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), abs_pow,
      abs_inv, abs_neg, Nat.abs_ofNat, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, Real.enorm_eq_ofReal_abs]
  calc ∫⁻ p, (4 : ℝ≥0∞)⁻¹ ^ d * ‖(mahlerHessian φ p).det‖ₑ * f (mahlerMap φ p)
      = ∫⁻ p in S, ENNReal.ofReal |(fderiv ℝ (mahlerMap φ) p).det| * f (mahlerMap φ p) := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr_ae ?_
        filter_upwards [hGae] with p hp
        by_cases hp₀ : (mahlerHessian φ p).det = 0
        · simp [S, hp₀]
        · have hpS : p ∈ S := ⟨hp, hp₀⟩
          rw [Set.indicator_of_mem hpS, hdet hp]
    _ = ∫⁻ q in mahlerMap φ '' S, f q :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
          (fun p hp ↦ (hasFDerivAt_mahlerMap p hp.1.1
            hp.1.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hinj f).symm
    _ ≤ ∫⁻ q, f q := setLIntegral_le_lintegral _ _

/-- **The lower bound for the Mahler integral** (B. Berndtsson, *Complex integrals and Kuperberg's
proof of the Bourgain-Milman theorem*, (2.3), p. 4, the first member against the last): for `φ`
even and convex on `ℝᵈ` with a gradient `∇φ` that is differentiable almost everywhere,
`4⁻ᵈ |∫ exp (-(z · ζ̄) / 2) det (φ''(x) + φ''(y)) dx dy| ≤ ∫ exp (-(φ(t) + φ*(s))) dt ds`, both
integrals over `ℝᵈ × ℝᵈ`.

This is more general than the paper, where `φ` is smooth and strictly convex. Strict convexity is
not needed: the integrand on the left is `0` where the determinant is, and `mahlerMap φ` is
injective on the other pairs of points at which `φ` is differentiable. Differentiability of `φ` is
no hypothesis: `φ` is differentiable where `∇φ` is continuous, although `∇φ` is `0` by convention
where `φ` is not differentiable.

One factor `2⁻ᵈ` stands in (2.3). The other comes from `Ω`, which by Remark 1 of the paper (p. 6) is
`2⁻ᵈ det (φ''(x) + φ''(y)) dx dy` up to orientation.

The right side is `mahlerIntegral φ`. It is an integral in `[0, ∞]`, so that an infinite one is not
read as `0`, and `exp (-φ*(s))` is `0` in it exactly where the Legendre transform `φ*(s)` is `∞`.
Where the integrand on the left is not integrable, Lean reads the integral on the left as `0`; by
the middle member of (2.3) this happens only where the right side is infinite. -/
theorem ConvexOn.enorm_integral_mahlerIntegrand_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (heven : Function.Even φ)
    (hgrad : ∀ᵐ x, DifferentiableAt ℝ (∇ φ) x) :
    (4 : ℝ≥0∞)⁻¹ ^ d * ‖∫ p, mahlerIntegrand φ p‖ₑ ≤ mahlerIntegral φ := by
  have hdiff : ∀ᵐ x, DifferentiableAt ℝ φ x := hgrad.mono fun x hx ↦
    hφ.differentiableAt_of_continuousAt_gradient Filter.univ_mem hx.continuousAt
  have hdiff₂ : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ φ p.1 ∧ DifferentiableAt ℝ φ p.2 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae hdiff).and
      (Measure.quasiMeasurePreserving_snd.ae hdiff)
  calc (4 : ℝ≥0∞)⁻¹ ^ d * ‖∫ p, mahlerIntegrand φ p‖ₑ
      ≤ (4 : ℝ≥0∞)⁻¹ ^ d * ∫⁻ p, ‖mahlerIntegrand φ p‖ₑ := by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ p, (4 : ℝ≥0∞)⁻¹ ^ d * ‖mahlerIntegrand φ p‖ₑ :=
        (lintegral_const_mul' _ _ (by finiteness)).symm
    _ ≤ ∫⁻ p, (4 : ℝ≥0∞)⁻¹ ^ d * ‖(mahlerHessian φ p).det‖ₑ *
          (ENNReal.ofReal (Real.exp (-φ (mahlerMap φ p).1)) *
            expNegLegendre φ (mahlerMap φ p).2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hdiff₂] with p hp
        rw [mahlerIntegrand_apply, enorm_mul, mul_comm ‖mahlerWeight φ p‖ₑ, ← mul_assoc,
          ← ofReal_norm (Complex.ofReal _), Complex.norm_real, ofReal_norm]
        gcongr
        exact hφ.enorm_mahlerWeight_le heven hp.1 hp.2
    _ ≤ mahlerIntegral φ := by
        rw [mahlerIntegral_def]
        exact hφ.lintegral_enorm_det_mul_comp_mahlerMap_le hgrad
          fun q ↦ ENNReal.ofReal (Real.exp (-φ q.1)) * expNegLegendre φ q.2
