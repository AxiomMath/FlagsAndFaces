module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Further properties of the gradient

This file adds to `Mathlib.Analysis.Calculus.Gradient.Basic` the behaviour of the gradient `∇ f`
under sums and scalar multiples of functions, its smoothness and its derivative.

The gradient is the derivative read through the Riesz isometry `InnerProductSpace.toDual`. Over `ℂ`
this isometry is conjugate-linear, so the results on the smoothness and the derivative of `∇ f` are
stated over `ℝ`.

## Main statements

* `HasGradientAt.add`, `HasGradientAt.const_smul`, `gradient_add`, `gradient_const_smul`: the
  gradient of a sum and of a scalar multiple.
* `ContDiffAt.gradient_right`, `ContDiff.gradient_right`: the gradient of a function of class
  `C^(m + 1)` is of class `C^m`.
* `ContDiffAt.differentiableAt_gradient`, `ContDiff.differentiable_gradient`: the gradient of a
  function of class `C^n` with `2 ≤ n` is differentiable.
* `inner_fderiv_gradient_left`: the derivative of the gradient represents the second derivative.
* `EuclideanSpace.gradient_apply`, `EuclideanSpace.fderiv_gradient_apply`: the coordinates of the
  gradient and of its derivative are the first and the second partial derivatives.
* `hasGradientAt_norm_sq_div_two`: the gradient of `‖x‖ ^ 2 / 2` is `x`.
-/

public section

open InnerProductSpace
open scoped ComplexConjugate Gradient RealInnerProductSpace

section RCLike

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {f g : F → 𝕜} {f' g' x : F}

/-- If `f` and `g` have the gradients `f'` and `g'` at `x`, then `f + g` has the gradient `f' + g'`
there. -/
theorem HasGradientAt.add (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (f + g) (f' + g') x := by
  simpa [hasGradientAt_iff_hasFDerivAt] using hf.hasFDerivAt.add hg.hasFDerivAt

/-- If `f` has the gradient `f'` at `x`, then `c • f` has the gradient `conj c • f'` there. -/
theorem HasGradientAt.const_smul (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (c • f) (conj c • f') x := by
  simpa [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ] using hf.hasFDerivAt.const_smul c

/-- The gradient of a sum is the sum of the gradients. -/
theorem gradient_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x :=
  (hf.hasGradientAt.add hg.hasGradientAt).gradient

/-- The gradient is conjugate-homogeneous in the function. No differentiability is needed: if `f` is
not differentiable at `x` and `c ≠ 0`, then neither is `c • f`, and both sides are `0`. -/
theorem gradient_const_smul (c : 𝕜) (f : F → 𝕜) (x : F) : ∇ (c • f) x = conj c • ∇ f x :=
  (toDual 𝕜 F).injective <| by simp [fderiv_const_smul_field, map_smulₛₗ]

end RCLike

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {f g : F → ℝ} {x : F} {m n : WithTop ℕ∞}

/-- The gradient of a function that is `C^n` at a point is `C^m` there, if `m + 1 ≤ n`. -/
theorem ContDiffAt.gradient_right (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (∇ f) x := by
  let e : F ≃ₗᵢ[ℝ] StrongDual ℝ F := toDual ℝ F
  have h : e ∘ ∇ f = fderiv ℝ f := toDual_comp_gradient
  have hd : ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right hmn
  rwa [← h, ← e.coe_toContinuousLinearEquiv, e.toContinuousLinearEquiv.comp_contDiffAt_iff] at hd

/-- The gradient of a `C^n` function is `C^m`, if `m + 1 ≤ n`. -/
theorem ContDiff.gradient_right (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) : ContDiff ℝ m (∇ f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.gradient_right hmn

/-- The gradient of a function that is `C^n` at a point is differentiable there, if `2 ≤ n`. -/
theorem ContDiffAt.differentiableAt_gradient (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) :
    DifferentiableAt ℝ (∇ f) x :=
  (hf.gradient_right (m := 1) (one_add_one_eq_two.trans_le hn)).differentiableAt one_ne_zero

/-- The gradient of a `C^n` function is differentiable, if `2 ≤ n`. -/
theorem ContDiff.differentiable_gradient (hf : ContDiff ℝ n f) (hn : 2 ≤ n) :
    Differentiable ℝ (∇ f) :=
  fun _ ↦ hf.contDiffAt.differentiableAt_gradient hn

/-- The derivative of the gradient represents the second derivative. Where `fderiv ℝ f` is not
differentiable, neither is `∇ f`, and both sides are `0`. -/
@[simp]
theorem inner_fderiv_gradient_left (f : F → ℝ) (x v w : F) :
    ⟪fderiv ℝ (∇ f) x v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
  let e : F ≃ₗᵢ[ℝ] StrongDual ℝ F := toDual ℝ F
  have he (u : F) : e u w = ⟪u, w⟫ := toDual_apply_apply
  have h : e ∘ ∇ f = fderiv ℝ f := toDual_comp_gradient
  simp [← h, e.comp_fderiv, he]

/-- The derivative of the gradient is additive in the function. -/
theorem fderiv_gradient_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (∇ (f + g)) x = fderiv ℝ (∇ f) x + fderiv ℝ (∇ g) x := by
  have hev : ∇ (f + g) =ᶠ[nhds x] ∇ f + ∇ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact gradient_add (hfy.differentiableAt two_ne_zero) (hgy.differentiableAt two_ne_zero)
  rw [hev.fderiv_eq,
    fderiv_add (hf.differentiableAt_gradient le_rfl) (hg.differentiableAt_gradient le_rfl)]

/-- The derivative of the gradient is homogeneous in the function. -/
theorem fderiv_gradient_const_smul (c : ℝ) (f : F → ℝ) (x : F) :
    fderiv ℝ (∇ (c • f)) x = c • fderiv ℝ (∇ f) x := by
  have h : ∇ (c • f) = c • ∇ f := by
    ext1 y
    simp [gradient_const_smul]
  rw [h, fderiv_const_smul_field, Pi.smul_apply]

/-- The gradient of `‖x‖ ^ 2 / 2` is `x`. -/
theorem hasGradientAt_norm_sq_div_two (x : F) : HasGradientAt (fun y : F ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
  ext y
  simp

end Real

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of the gradient are the partial derivatives. -/
theorem gradient_apply (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  simp [← inner_gradient_left, inner_single_right]

/-- The coordinates of the derivative of the gradient are the second partial derivatives. Where
`fderiv ℝ f` is not differentiable, neither is `∇ f`, and both sides are `0`. -/
theorem fderiv_gradient_apply (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (∇ f) x v i = fderiv ℝ (fderiv ℝ f) x v (single i 1) := by
  simp [← inner_fderiv_gradient_left, inner_single_right]

end EuclideanSpace
