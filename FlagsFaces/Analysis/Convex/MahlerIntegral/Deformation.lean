module

public import FlagsFaces.Analysis.Convex.MahlerIntegral.Contour
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
import FlagsFaces.Analysis.Calculus.Gradient
import FlagsFaces.Analysis.Calculus.LineDeriv.IntegrationByParts
import FlagsFaces.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deformation of the contour of the Mahler integral

The integral of `exp (-(z · ζ̄) / 2) Ω` over the contour `ξ = ∇φ(x)`, `η = ∇φ(y)` does not change
when `φ` is deformed to `|x|² / 2`. This file proves that for the functions `φ` with bounded second
derivatives for which `x · ∇φ(x)` grows at least linearly.

The file follows Berndtsson's paper. It departs from the argument in Kuperberg's own paper, which
works with Gauss linking integrals. Two steps are not Berndtsson's:

* The class of functions is wider than the paper's, which asks for `|x|² / 2 + C` outside a ball.
  The functions of the paper lie in it, and the argument needs only that the integrand decays
  exponentially, uniformly along the segment from `|x|² / 2` to `φ`.
* The derivative in `t` is taken under the integral, in place of the Stokes theorem in the variables
  `x, y, t`. By `hasDerivAt_mahlerIntegrand_add_smul` it is the integral of a divergence, which is
  `0`.

## Main statements

* `integral_mahlerIntegrand_eq_of_le_inner_gradient`: the integral is the same for any two functions
  of the class.
* `integral_mahlerIntegrand_eq_integral_norm_sq_div_two`: the integral for `φ` is the integral for
  `|x|² / 2`.

## References

* B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman theorem*,
  arXiv:2008.00838v4
-/

public section

open MeasureTheory
open scoped Gradient RealInnerProductSpace

section ModerateGrowth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For `t` in `[0, 1]`, the function `f t` is continuously differentiable, `f` is differentiable in
`t` at each point, and `f t` and the derivative of `f` in `t` are bounded by one polynomial in the
norm, uniformly in `t`. Nothing is said of the size of the derivative of `f t`. -/
private def ModerateGrowth (f : ℝ → X → ℂ) : Prop :=
  ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (f t) ∧ ∀ p,
    DifferentiableAt ℝ (fun s ↦ f s p) t ∧
    ‖f t p‖ ≤ K * (1 + ‖p‖) ^ m ∧ ‖deriv (fun s ↦ f s p) t‖ ≤ K * (1 + ‖p‖) ^ m

namespace ModerateGrowth

/-- A constant has moderate growth. -/
private theorem const (c : ℂ) : ModerateGrowth fun _ (_ : X) ↦ c :=
  ⟨‖c‖, 0, norm_nonneg c, fun _ _ ↦ ⟨contDiff_const, fun _ ↦
    ⟨differentiableAt_const _, by simp, by simp⟩⟩⟩

/-- The parameter `t` has moderate growth. -/
private theorem param : ModerateGrowth fun t (_ : X) ↦ (t : ℂ) := by
  refine ⟨1, 0, zero_le_one, fun t ht ↦ ⟨contDiff_const, fun p ↦ ?_⟩⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  exact ⟨hderiv.differentiableAt, by simpa [abs_of_nonneg ht.1] using ht.2,
    by simp [hderiv.deriv]⟩

/-- A function of moderate growth that does not depend on `t`: a continuously differentiable
function with a linear bound, composed with linear maps on both sides. -/
private theorem of_norm_le {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {H : Y → Z} (hH : ContDiff ℝ 1 H) {A : ℝ}
    (hA : ∀ y, ‖H y‖ ≤ A * (1 + ‖y‖)) (T : Z →L[ℝ] ℂ) (L : X →L[ℝ] Y) :
    ModerateGrowth fun _ p ↦ T (H (L p)) := by
  have hA₀ : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  refine ⟨‖T‖ * (A * (1 + ‖L‖)), 1, by positivity, fun _ _ ↦
    ⟨T.contDiff.comp (hH.comp L.contDiff), fun p ↦
      ⟨differentiableAt_const _, ?_, by simpa using by positivity⟩⟩⟩
  calc ‖T (H (L p))‖ ≤ ‖T‖ * (A * (1 + ‖L p‖)) := T.le_opNorm_of_le (hA _)
    _ ≤ ‖T‖ * (A * (1 + ‖L‖ * ‖p‖)) := by gcongr; exact L.le_opNorm p
    _ ≤ ‖T‖ * (A * ((1 + ‖L‖) * (1 + ‖p‖))) := by
        gcongr
        linarith [norm_nonneg L, norm_nonneg p]
    _ = ‖T‖ * (A * (1 + ‖L‖)) * (1 + ‖p‖) ^ 1 := by ring

/-- Moderate growth is stable under sums. -/
private theorem add {f g : ℝ → X → ℂ} (hf : ModerateGrowth f) (hg : ModerateGrowth g) :
    ModerateGrowth fun t p ↦ f t p + g t p := by
  obtain ⟨K, m, hK, hf⟩ := hf
  obtain ⟨L, n, hL, hg⟩ := hg
  refine ⟨K + L, m + n, by positivity, fun t ht ↦ ⟨(hf t ht).1.add (hg t ht).1, fun p ↦ ?_⟩⟩
  obtain ⟨hf₁, hf₂, hf₃⟩ := (hf t ht).2 p
  obtain ⟨hg₁, hg₂, hg₃⟩ := (hg t ht).2 p
  have one_le : 1 ≤ 1 + ‖p‖ := by simp
  have hm : K * (1 + ‖p‖) ^ m ≤ K * (1 + ‖p‖) ^ (m + n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le (by lia)) hK
  have hn : L * (1 + ‖p‖) ^ n ≤ L * (1 + ‖p‖) ^ (m + n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le (by lia)) hL
  refine ⟨hf₁.add hg₁, (norm_add_le _ _).trans (by linarith), ?_⟩
  rw [deriv_fun_add hf₁ hg₁]
  exact (norm_add_le _ _).trans (by linarith)

/-- Moderate growth is stable under products. -/
private theorem mul {f g : ℝ → X → ℂ} (hf : ModerateGrowth f) (hg : ModerateGrowth g) :
    ModerateGrowth fun t p ↦ f t p * g t p := by
  obtain ⟨K, m, hK, hf⟩ := hf
  obtain ⟨L, n, hL, hg⟩ := hg
  refine ⟨2 * (K * L), m + n, by positivity, fun t ht ↦
    ⟨(hf t ht).1.mul (hg t ht).1, fun p ↦ ?_⟩⟩
  obtain ⟨hf₁, hf₂, hf₃⟩ := (hf t ht).2 p
  obtain ⟨hg₁, hg₂, hg₃⟩ := (hg t ht).2 p
  have key {a b : ℝ} (hb : 0 ≤ b) (ha' : a ≤ K * (1 + ‖p‖) ^ m) (hb' : b ≤ L * (1 + ‖p‖) ^ n) :
      a * b ≤ K * L * (1 + ‖p‖) ^ (m + n) :=
    (mul_le_mul ha' hb' hb (by positivity)).trans_eq (by ring)
  refine ⟨hf₁.mul hg₁, ?_, ?_⟩
  · rw [norm_mul]
    have hKL : 0 ≤ K * L * (1 + ‖p‖) ^ (m + n) := by positivity
    linarith [key (norm_nonneg _) hf₂ hg₂]
  · rw [deriv_fun_mul hf₁ hg₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    linarith [key (norm_nonneg _) hf₂ hg₃, key (norm_nonneg _) hf₃ hg₂]

/-- Moderate growth is stable under finite sums. -/
private theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → ℂ}
    (hf : ∀ i, ModerateGrowth (f i)) : ModerateGrowth fun t p ↦ ∑ i ∈ s, f i t p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

/-- Moderate growth is stable under finite products. -/
private theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → ℂ}
    (hf : ∀ i, ModerateGrowth (f i)) : ModerateGrowth fun t p ↦ ∏ i ∈ s, f i t p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 1
  | insert i s hi ih => simpa [Finset.prod_insert hi] using (hf i).mul ih

/-- The determinant of a real matrix whose entries have moderate growth has moderate growth. -/
private theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → X → Matrix ι ι ℝ}
    (hA : ∀ i j, ModerateGrowth fun t p ↦ (A t p i j : ℂ)) :
    ModerateGrowth fun t p ↦ ((A t p).det : ℂ) := by
  simp only [Matrix.det_apply', Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  exact sum _ fun σ ↦ (const _).mul (prod _ fun i ↦ hA _ _)

/-- The entries of the adjugate of a real matrix whose entries have moderate growth have moderate
growth. -/
private theorem adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → X → Matrix ι ι ℝ}
    (hA : ∀ i j, ModerateGrowth fun t p ↦ (A t p i j : ℂ)) (k j : ι) :
    ModerateGrowth fun t p ↦ ((A t p).adjugate k j : ℂ) := by
  simp only [Matrix.adjugate_apply]
  refine det fun i l ↦ ?_
  by_cases hij : i = j
  · simpa [Matrix.updateRow_apply, hij] using const _
  · simpa [Matrix.updateRow_apply, hij] using hA i l

/-- A combination `t f + (1 - t) g` of two families of moderate growth has moderate growth. -/
private theorem segment {f g : ℝ → X → ℂ} (hf : ModerateGrowth f) (hg : ModerateGrowth g) :
    ModerateGrowth fun t p ↦ (t : ℂ) * f t p + (1 - t : ℂ) * g t p := by
  have hsub : ModerateGrowth fun t (_ : X) ↦ (1 - t : ℂ) := by
    simpa [← sub_eq_add_neg] using (const 1).add ((const (-1)).mul param)
  exact (param.mul hf).add (hsub.mul hg)

/-- **The uniform bound.** If `h t` and `G t` have moderate growth and the real part of `h t p` is
at most `c - b ‖p‖` with `b > 0`, then `exp (h t) * G t` and its derivative in `t` are bounded by
one integrable function, uniformly for `t` in `[0, 1]`. -/
private theorem exists_integrable_bound [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {h G : ℝ → X → ℂ} (hh : ModerateGrowth h)
    (hG : ModerateGrowth G) {b c : ℝ} (hb : 0 < b)
    (hre : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, (h t p).re ≤ c - b * ‖p‖) :
    ∃ B : X → ℝ, Integrable B μ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiff ℝ 1 (fun p ↦ Complex.exp (h t p) * G t p) ∧ ∀ p,
        DifferentiableAt ℝ (fun s ↦ Complex.exp (h s p) * G s p) t ∧
        ‖Complex.exp (h t p) * G t p‖ ≤ B p ∧
        ‖deriv (fun s ↦ Complex.exp (h s p) * G s p) t‖ ≤ B p := by
  obtain ⟨K, m, hK, hh⟩ := hh
  obtain ⟨L, n, hL, hG⟩ := hG
  set N := Module.finrank ℝ X + 1 with hN
  let S := Real.exp (c + b) * ((m + n + N).factorial / b ^ (m + n + N))
  have hexp (p : X) : Real.exp (c - b * ‖p‖) * (1 + ‖p‖) ^ (m + n + N) ≤ S := by
    have hsplit : Real.exp (c - b * ‖p‖) = Real.exp (c + b) * Real.exp (-(b * (1 + ‖p‖))) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit, mul_assoc, mul_comm (Real.exp (-_))]
    exact mul_le_mul_of_nonneg_left (Real.pow_mul_exp_neg_mul_le hb (by positivity) _)
      (Real.exp_nonneg _)
  refine ⟨fun p ↦ (L + K * L) * S * (1 + ‖p‖) ^ (-(N : ℝ)),
    (integrable_one_add_norm (by simp [hN])).const_mul _, fun t ht ↦
      ⟨(hh t ht).1.cexp.mul (hG t ht).1, fun p ↦ ?_⟩⟩
  obtain ⟨hh₁, -, hh₃⟩ := (hh t ht).2 p
  obtain ⟨hG₁, hG₂, hG₃⟩ := (hG t ht).2 p
  have one_le : 1 ≤ 1 + ‖p‖ := by simp
  have hLn : L * (1 + ‖p‖) ^ n ≤ L * (1 + ‖p‖) ^ (m + n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le (by lia)) hL
  have key {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ (L + K * L) * (1 + ‖p‖) ^ (m + n)) :
      ‖Complex.exp (h t p)‖ * a ≤ (L + K * L) * S * (1 + ‖p‖) ^ (-(N : ℝ)) := by
    rw [Complex.norm_exp, Real.rpow_neg (by positivity), Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc Real.exp (h t p).re * a * (1 + ‖p‖) ^ N
        ≤ Real.exp (c - b * ‖p‖) * ((L + K * L) * (1 + ‖p‖) ^ (m + n)) * (1 + ‖p‖) ^ N := by
          gcongr
          exact hre t ht p
      _ = (L + K * L) * (Real.exp (c - b * ‖p‖) * (1 + ‖p‖) ^ (m + n + N)) := by ring
      _ ≤ (L + K * L) * S := by
          gcongr
          exact hexp p
  have hKL : 0 ≤ K * L * (1 + ‖p‖) ^ (m + n) := by positivity
  have hderiv := hh₁.hasDerivAt.cexp.fun_mul hG₁.hasDerivAt
  refine ⟨hderiv.differentiableAt, ?_, ?_⟩
  · rw [norm_mul]
    exact key (norm_nonneg _) (by linarith)
  · have hprod : ‖G t p‖ * ‖deriv (fun s ↦ h s p) t‖ ≤ K * L * (1 + ‖p‖) ^ (m + n) :=
      (mul_le_mul hG₂ hh₃ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    refine le_trans ?_ (key (a := ‖deriv (fun s ↦ G s p) t‖ + ‖G t p‖ * ‖deriv (fun s ↦ h s p) t‖)
      (by positivity) (by linarith))
    rw [hderiv.deriv]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_mul]
    ring

end ModerateGrowth

end ModerateGrowth

section Segment

variable {d : ℕ} {φ φ₀ φ₁ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The function `φ` is three times continuously differentiable, with bounded second derivative. -/
private def BoundedSecondDeriv (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 3 φ ∧ ∃ A, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ A

namespace BoundedSecondDeriv

/-- A bound on the second iterated derivative, as a bound on the repeated derivative. -/
private theorem of_iteratedFDeriv (hφ : ContDiff ℝ 3 φ) {M : ℝ}
    (hbound : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) : BoundedSecondDeriv φ := by
  refine ⟨hφ, M, fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hbound x

section Growth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The partial derivatives of `φ` have moderate growth. -/
private theorem moderateGrowth_gradient (hφ : BoundedSecondDeriv φ)
    (L : X →L[ℝ] EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ModerateGrowth fun _ p ↦ (∇ φ (L p) j : ℂ) := by
  obtain ⟨A, hA⟩ := hφ.2
  have hlinear (x : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ φ x‖ ≤ (‖fderiv ℝ φ 0‖ + A) * (1 + ‖x‖) := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ (hφ.1.fderiv_right (m := 2) (by norm_num)).differentiable two_ne_zero y)
      (fun y _ ↦ hA y) (Set.mem_univ 0) (Set.mem_univ x)
    rw [sub_zero] at hmv
    linarith [norm_le_norm_add_norm_sub' (fderiv ℝ φ x) (fderiv ℝ φ 0),
      (norm_nonneg _).trans (hA 0), mul_nonneg (norm_nonneg (fderiv ℝ φ 0)) (norm_nonneg x)]
  simpa [EuclideanSpace.gradient_apply] using ModerateGrowth.of_norm_le
    (hφ.1.fderiv_right (m := 1) (by norm_num)) hlinear
    (Complex.ofRealCLM ∘L ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) L

/-- The second partial derivatives of `φ` have moderate growth. -/
private theorem moderateGrowth_fderiv_gradient (hφ : BoundedSecondDeriv φ)
    (L : X →L[ℝ] EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    ModerateGrowth fun _ p ↦ (fderiv ℝ (∇ φ) (L p) (EuclideanSpace.single k 1) j : ℂ) := by
  obtain ⟨A, hA⟩ := hφ.2
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hcont : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.1.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  simpa [EuclideanSpace.fderiv_gradient_apply] using ModerateGrowth.of_norm_le hcont
    (fun x ↦ (hA x).trans (le_mul_of_one_le_right hA₀ (by simp)))
    (Complex.ofRealCLM ∘L ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1) ∘L
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (EuclideanSpace.single k 1)) L

end Growth

/-- The covector `ζ̄` has moderate growth. -/
private theorem moderateGrowth_mahlerCovector (hφ : BoundedSecondDeriv φ) (j : Fin d) :
    ModerateGrowth fun _ p ↦ mahlerCovector φ p j := by
  have hgrad := hφ.moderateGrowth_gradient (j := j)
    (X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  simpa [mahlerCovector_apply, sub_eq_add_neg] using (hgrad (.fst ℝ _ _)).add
    ((ModerateGrowth.const (-Complex.I)).mul (hgrad (.snd ℝ _ _)))

/-- The entries of the matrix `φ''(x) + φ''(y)` have moderate growth. -/
private theorem moderateGrowth_mahlerHessian (hφ : BoundedSecondDeriv φ) (j k : Fin d) :
    ModerateGrowth fun _ p ↦ (mahlerHessian φ p j k : ℂ) := by
  have hsecond := hφ.moderateGrowth_fderiv_gradient (j := j) (k := k)
    (X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  simpa [mahlerHessian_apply] using (hsecond (.fst ℝ _ _)).add (hsecond (.snd ℝ _ _))

/-- The covector `ζ̄` has moderate growth along the segment. -/
private theorem moderateGrowth_mahlerCovector_segment (h₀ : BoundedSecondDeriv φ₀)
    (h₁ : BoundedSecondDeriv φ₁) (j : Fin d) :
    ModerateGrowth fun t p ↦ mahlerCovector (t • φ₁ + (1 - t) • φ₀) p j := by
  have hd₀ := h₀.1.differentiable three_ne_zero
  have hd₁ := h₁.1.differentiable three_ne_zero
  have hseg (t : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      mahlerCovector (t • φ₁ + (1 - t) • φ₀) p j =
        t * mahlerCovector φ₁ p j + (1 - t) * mahlerCovector φ₀ p j := by
    have hφ : t • φ₁ + (1 - t) • φ₀ = φ₀ + t • φ₁ + (-t) • φ₀ := by module
    rw [hφ, mahlerCovector_add_smul p ((hd₀ _).add ((hd₁ _).const_smul t))
      ((hd₀ _).add ((hd₁ _).const_smul t)) (hd₀ _) (hd₀ _),
      mahlerCovector_add_smul p (hd₀ _) (hd₀ _) (hd₁ _) (hd₁ _)]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_neg]
    ring
  simpa [hseg] using (h₁.moderateGrowth_mahlerCovector j).segment
    (h₀.moderateGrowth_mahlerCovector j)

/-- The velocity of the covector `ζ̄` has moderate growth. -/
private theorem moderateGrowth_mahlerCovector_sub (h₀ : BoundedSecondDeriv φ₀)
    (h₁ : BoundedSecondDeriv φ₁) (j : Fin d) :
    ModerateGrowth fun _ p ↦ mahlerCovector (φ₁ - φ₀) p j := by
  have hd₀ := h₀.1.differentiable three_ne_zero
  have hd₁ := h₁.1.differentiable three_ne_zero
  have hsub (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      mahlerCovector (φ₁ - φ₀) p j = mahlerCovector φ₁ p j + -1 * mahlerCovector φ₀ p j := by
    have hφ : φ₁ - φ₀ = φ₁ + (-1 : ℝ) • φ₀ := by module
    rw [hφ, mahlerCovector_add_smul p (hd₁ _) (hd₁ _) (hd₀ _) (hd₀ _)]
    simp
  simpa [hsub] using (h₁.moderateGrowth_mahlerCovector j).add
    ((ModerateGrowth.const (-1)).mul (h₀.moderateGrowth_mahlerCovector j))

/-- The entries of the matrix `φ''(x) + φ''(y)` have moderate growth along the segment. -/
private theorem moderateGrowth_mahlerHessian_segment (h₀ : BoundedSecondDeriv φ₀)
    (h₁ : BoundedSecondDeriv φ₁) (j k : Fin d) :
    ModerateGrowth fun t p ↦ (mahlerHessian (t • φ₁ + (1 - t) • φ₀) p j k : ℂ) := by
  have hc₀ (x : EuclideanSpace ℝ (Fin d)) : ContDiffAt ℝ 2 φ₀ x :=
    (h₀.1.of_le (by norm_num)).contDiffAt
  have hc₁ (x : EuclideanSpace ℝ (Fin d)) : ContDiffAt ℝ 2 φ₁ x :=
    (h₁.1.of_le (by norm_num)).contDiffAt
  have hseg (t : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      mahlerHessian (t • φ₁ + (1 - t) • φ₀) p j k =
        t * mahlerHessian φ₁ p j k + (1 - t) * mahlerHessian φ₀ p j k := by
    have hφ : t • φ₁ + (1 - t) • φ₀ = φ₀ + t • φ₁ + (-t) • φ₀ := by module
    rw [hφ, mahlerHessian_add_smul (φ := φ₀ + t • φ₁) p ((hc₀ _).add ((hc₁ _).const_smul t))
      ((hc₀ _).add ((hc₁ _).const_smul t)) (hc₀ _) (hc₀ _),
      mahlerHessian_add_smul p (hc₀ _) (hc₀ _) (hc₁ _) (hc₁ _)]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simpa [hseg] using (h₁.moderateGrowth_mahlerHessian j k).segment
    (h₀.moderateGrowth_mahlerHessian j k)

end BoundedSecondDeriv

/-- The real part of the exponent decays linearly, uniformly along the segment. The function `φ₁`
need not be differentiable: at a point where it is not, neither is `t φ₁ + (1 - t) φ₀` for `t ≠ 0`,
and both gradients are `0` by Mathlib's convention. -/
private theorem re_exponent_le (h₀ : Differentiable ℝ φ₀) {r C : ℝ} (hr : 0 < r)
    (hg₀ : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₀ x⟫) (hg₁ : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₁ x⟫)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (-(1 / 2) * ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) *
      mahlerCovector (t • φ₁ + (1 - t) • φ₀) p j).re ≤ C - r / 2 * ‖p‖ := by
  have hseg (x : EuclideanSpace ℝ (Fin d)) :
      r * ‖x‖ - C ≤ ⟪x, ∇ (t • φ₁ + (1 - t) • φ₀) x⟫ := by
    by_cases hx : DifferentiableAt ℝ φ₁ x
    · rw [gradient_add (hx.const_smul t) ((h₀ x).const_smul (1 - t)), gradient_const_smul,
        gradient_const_smul, conj_trivial, conj_trivial, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (hg₁ x) ht.1,
        mul_le_mul_of_nonneg_left (hg₀ x) (sub_nonneg.2 ht.2)]
    · obtain rfl | ht₀ := eq_or_ne t 0
      · simpa using hg₀ x
      · let := invertibleOfNonzero ht₀
        have hsum : ¬DifferentiableAt ℝ (t • φ₁ + (1 - t) • φ₀) x := by
          rwa [((h₀ x).const_smul (1 - t)).add_iff_left, differentiableAt_smul_iff]
        simpa [gradient_eq_zero_of_not_differentiableAt hsum,
          gradient_eq_zero_of_not_differentiableAt hx] using hg₁ x
  have hnorm : r * ‖p‖ ≤ r * (‖p.1‖ + ‖p.2‖) := by
    gcongr
    exact max_le (by simp) (by simp)
  have hre := norm_mahlerWeight (t • φ₁ + (1 - t) • φ₀) p
  rw [mahlerWeight_apply, Complex.norm_exp, Real.exp_eq_exp, real_inner_comm p.1,
    real_inner_comm p.2] at hre
  rw [hre]
  linarith [hseg p.1, hseg p.2]

/-- The exponential weight along the segment, times a family of moderate growth, is bounded by one
integrable function, and so is its derivative in `t`. -/
private theorem exists_bound_mahlerWeight_mul (h₀ : BoundedSecondDeriv φ₀)
    (h₁ : BoundedSecondDeriv φ₁) {r C : ℝ} (hr : 0 < r)
    (hg₀ : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₀ x⟫) (hg₁ : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₁ x⟫)
    {G : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ} (hG : ModerateGrowth G) :
    ∃ B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ, Integrable B ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiff ℝ 1 (fun p ↦ mahlerWeight (t • φ₁ + (1 - t) • φ₀) p * G t p) ∧ ∀ p,
          DifferentiableAt ℝ (fun s ↦ mahlerWeight (s • φ₁ + (1 - s) • φ₀) p * G s p) t ∧
          ‖mahlerWeight (t • φ₁ + (1 - t) • φ₀) p * G t p‖ ≤ B p ∧
          ‖deriv (fun s ↦ mahlerWeight (s • φ₁ + (1 - s) • φ₀) p * G s p) t‖ ≤ B p := by
  have hcoord (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) (j : Fin d) : ModerateGrowth fun _ p ↦ (L p j : ℂ) := by
    simpa using ModerateGrowth.of_norm_le (A := 1) contDiff_id (fun y ↦ by simp)
      (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j) L
  simp only [mahlerWeight_apply, Measure.volume_eq_prod]
  refine ModerateGrowth.exists_integrable_bound _ ?_ hG (half_pos hr) fun t ht p ↦
    re_exponent_le (h₀.1.differentiable three_ne_zero) hr hg₀ hg₁ ht p
  exact (ModerateGrowth.const (-(1 / 2))).mul <| .sum _ fun j ↦
    ((hcoord (.fst ℝ _ _) j).add ((ModerateGrowth.const Complex.I).mul
      (hcoord (.snd ℝ _ _) j))).mul (h₀.moderateGrowth_mahlerCovector_segment h₁ j)

/-- The integral of the Mahler integrand is the same for two functions with bounded second
derivatives whose radial derivatives grow at least linearly. The proof differentiates the integral
in `t` along the segment `t φ₁ + (1 - t) φ₀`, in place of the theorem of Stokes in the paper: the
derivative is the integral of a divergence, which is `0`. -/
private theorem integral_mahlerIntegrand_eq_of_growth (h₀ : BoundedSecondDeriv φ₀)
    (h₁ : BoundedSecondDeriv φ₁) {r C : ℝ} (hr : 0 < r)
    (hg₀ : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₀ x⟫) (hg₁ : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₁ x⟫) :
    ∫ p, mahlerIntegrand φ₁ p = ∫ p, mahlerIntegrand φ₀ p := by
  have hHess := h₀.moderateGrowth_mahlerHessian_segment h₁
  obtain ⟨B, hB, hJ⟩ := exists_bound_mahlerWeight_mul h₀ h₁ hr hg₀ hg₁ (.det hHess)
  choose B' hB' hF using fun k ↦ exists_bound_mahlerWeight_mul h₀ h₁ hr hg₀ hg₁ <|
    .sum Finset.univ fun j ↦ (ModerateGrowth.adjugate hHess k j).mul
      (h₀.moderateGrowth_mahlerCovector_sub h₁ j)
  simp only [← mahlerIntegrand_apply] at hJ
  simp only [← mahlerFlux_apply] at hF
  have hmeas (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      AEStronglyMeasurable (mahlerIntegrand (t • φ₁ + (1 - t) • φ₀)) :=
    (hJ t ht).1.continuous.aestronglyMeasurable
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ p, mahlerIntegrand (t • φ₁ + (1 - t) • φ₀) p)
      (Set.Icc 0 1) :=
    continuousOn_of_dominated hmeas (fun t ht ↦ .of_forall fun p ↦ ((hJ t ht).2 p).2.1) hB <|
      .of_forall fun p t ht ↦ ((hJ t ht).2 p).1.continuousAt.continuousWithinAt
  have hψ : ContDiff ℝ 3 (φ₁ - φ₀) := h₁.1.sub h₀.1
  have hψ₂ : ContDiff ℝ 2 (φ₁ - φ₀) := hψ.of_le (by norm_num)
  have hline (t : ℝ) : ContDiff ℝ 3 (φ₀ + t • (φ₁ - φ₀)) := h₀.1.add (hψ.const_smul t)
  have hclosed (t : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    hasDerivAt_mahlerIntegrand_add_smul p hψ₂.contDiffAt hψ₂.contDiffAt
      (hline t).contDiffAt (hline t).contDiffAt
  have hseg (s : ℝ) : φ₀ + s • (φ₁ - φ₀) = s • φ₁ + (1 - s) • φ₀ := by module
  simp only [hseg] at hclosed
  have hderiv (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ ∫ p, mahlerIntegrand (t • φ₁ + (1 - t) • φ₀) p) 0 t := by
    have ht' := Set.Ioo_subset_Icc_self ht
    have hfderiv (k : Fin d) (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        Continuous fun p ↦
          fderiv ℝ (fun q ↦ mahlerFlux (t • φ₁ + (1 - t) • φ₀) (φ₁ - φ₀) q k) p v :=
      ((hF k t ht').1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsum := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (s : ℝ) p ↦ mahlerIntegrand (s • φ₁ + (1 - s) • φ₀) p)
      (isOpen_Ioo.mem_nhds ht)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
        hmeas s (Set.Ioo_subset_Icc_self hs))
      (hB.mono' (hmeas t ht') (.of_forall fun p ↦ ((hJ t ht').2 p).2.1))
      (continuous_finsetSum _ fun k _ ↦ (hfderiv k (EuclideanSpace.single k 1, 0)).add
        (continuous_const.mul (hfderiv k (0, EuclideanSpace.single k 1)))).aestronglyMeasurable
      (.of_forall fun p s hs ↦ by
        rw [← (hclosed s p).deriv]
        exact ((hJ s (Set.Ioo_subset_Icc_self hs)).2 p).2.2)
      hB (.of_forall fun p s _ ↦ hclosed s p)
    have hint (k : Fin d) :
        Integrable fun p ↦ mahlerFlux (t • φ₁ + (1 - t) • φ₀) (φ₁ - φ₀) p k :=
      (hB' k).mono' (hF k t ht').1.continuous.aestronglyMeasurable
        (.of_forall fun p ↦ ((hF k t ht').2 p).2.1)
    -- The derivative is the sum over `k` of the derivatives of the `k`-th flux in the direction
    -- `(single k 1, 0)` and of its product with `i` in the direction `(0, single k 1)`.
    have hzero := integral_sum_fderiv_apply_eq_zero (μ := .prod volume volume)
      (Finset.univ : Finset (Fin d ⊕ Fin d))
      (F := Sum.elim (fun k p ↦ mahlerFlux (t • φ₁ + (1 - t) • φ₀) (φ₁ - φ₀) p k)
        fun k p ↦ Complex.I * mahlerFlux (t • φ₁ + (1 - t) • φ₀) (φ₁ - φ₀) p k)
      (v := Sum.elim (fun k ↦ (EuclideanSpace.single k 1, 0))
        fun k ↦ (0, EuclideanSpace.single k 1))
      (by rintro (k | k) -; exacts [(hF k t ht').1, contDiff_const.mul (hF k t ht').1])
      (by rintro (k | k) -; exacts [hint k, (hint k).const_mul _])
    rw [← Measure.volume_eq_prod] at hzero
    refine hsum.2.congr_deriv ?_
    simpa [Finset.sum_add_distrib,
      fderiv_const_mul ((hF _ t ht').1.differentiable one_ne_zero _)] using hzero
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    intervalIntegrable_const
  exact sub_eq_zero.1 (by simpa using hftc.symm)

/-- The integral of `exp (-(z · ζ̄) / 2) det (φ''(x) + φ''(y))` over `ℝᵈ × ℝᵈ` is the same for any
two functions `φ₀` and `φ₁` that are three times continuously differentiable, have bounded second
derivatives, and have radial derivatives `x · ∇φ(x)` that grow at least linearly. -/
theorem integral_mahlerIntegrand_eq_of_le_inner_gradient (h₀ : ContDiff ℝ 3 φ₀)
    (h₁ : ContDiff ℝ 3 φ₁) {M₀ M₁ r₀ r₁ C₀ C₁ : ℝ} (hM₀ : ∀ x, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ M₀)
    (hM₁ : ∀ x, ‖iteratedFDeriv ℝ 2 φ₁ x‖ ≤ M₁) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hg₀ : ∀ x, r₀ * ‖x‖ - C₀ ≤ ⟪x, ∇ φ₀ x⟫) (hg₁ : ∀ x, r₁ * ‖x‖ - C₁ ≤ ⟪x, ∇ φ₁ x⟫) :
    ∫ p, mahlerIntegrand φ₁ p = ∫ p, mahlerIntegrand φ₀ p := by
  refine integral_mahlerIntegrand_eq_of_growth (.of_iteratedFDeriv h₀ hM₀)
    (.of_iteratedFDeriv h₁ hM₁) (lt_min hr₀ hr₁) (C := max C₀ C₁) (fun x ↦ ?_) (fun x ↦ ?_)
  · refine le_trans ?_ (hg₀ x)
    gcongr
    exacts [min_le_left .., le_max_left ..]
  · refine le_trans ?_ (hg₁ x)
    gcongr
    exacts [min_le_right .., le_max_right ..]

end Segment

/-- B. Berndtsson, *Complex integrals and Kuperberg's proof of the
Bourgain-Milman theorem*, p. 5, the claim `I_{φ₀} = I_{φ₁}`: the integral of
`exp (-(z · ζ̄) / 2) det (φ''(x) + φ''(y))` over `ℝᵈ × ℝᵈ` is the same for `φ₁` as for
`φ₀(x) = |x|² / 2`. The constant `± 2⁻ᵈ` between this integral and the paper's `I_φ` stands on both
sides and is left out.

Here `φ₁` is three times continuously differentiable, its second derivative is bounded, and
`x · ∇φ₁(x) ≥ r |x| - C` for all `x`, with some `r > 0` and some real `C`. The paper takes `φ₁`
smooth with `φ₁(x) = |x|² / 2 + C'` for `|x| > R`. Such a function lies in the class of this
theorem: outside the ball its second derivative is the identity and `x · ∇φ₁(x) = |x|² ≥ |x| - 1`,
and on the ball both are bounded. The class also holds functions that grow only linearly. Convexity
is not needed. -/
theorem integral_mahlerIntegrand_eq_integral_norm_sq_div_two {d : ℕ}
    {φ₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ₁ : ContDiff ℝ 3 φ₁) {M r C : ℝ}
    (hbound : ∀ x, ‖iteratedFDeriv ℝ 2 φ₁ x‖ ≤ M) (hr : 0 < r)
    (hgrowth : ∀ x, r * ‖x‖ - C ≤ ⟪x, ∇ φ₁ x⟫) :
    ∫ p, mahlerIntegrand φ₁ p =
      ∫ p, mahlerIntegrand (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) p := by
  have hfderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) = innerSL ℝ := by
    ext x v
    simp [(hasGradientAt_norm_sq_div_two x).hasFDerivAt.fderiv]
  refine integral_mahlerIntegrand_eq_of_le_inner_gradient ((contDiff_norm_sq ℝ).div_const 2) hφ₁
    (M₀ := ‖innerSL (E := EuclideanSpace ℝ (Fin d)) ℝ‖) (fun x ↦ ?_) hbound one_pos hr (C₀ := 1)
    (fun x ↦ ?_) hgrowth
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfderiv,
      ContinuousLinearMap.fderiv]
  · rw [(hasGradientAt_norm_sq_div_two x).gradient, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
