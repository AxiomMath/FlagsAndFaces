module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import FlagsFaces.Analysis.Calculus.FDeriv.Matrix
import FlagsFaces.Analysis.Calculus.Gradient
import FlagsFaces.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The contour integrand of the Mahler integral

Let `φ` be a real function on `ℝᵈ`. Berndtsson bounds the integral of `exp (-(φ(t) + φ*(s)))` over
`ℝᵈ × ℝᵈ`, the Mahler integral of `φ`, from below by the integral of the form
`exp (-(z · ζ̄) / 2) Ω` over the contour `Λ = {(x, y, ξ, η) | ξ = ∇φ(x), η = ∇φ(y)}`. Here
`z = x + i y`, `ζ = ξ + i η`, and `Ω = ωᵈ / d!` with `ω = (i / 2) ∑ⱼ dzⱼ ∧ dζ̄ⱼ`. The dot product
is bilinear, without conjugation.

This file writes the form in the coordinates `x, y` of `Λ`, with no differential forms, and proves
that it stays closed along a line `φ + t ψ` of functions.

The file follows Berndtsson's paper. It departs from the argument in Kuperberg's own paper, which
works with Gauss linking integrals. The closed form of Berndtsson is written in coordinates, and the
identity is the same: along the line `φ + t ψ` the form is closed exactly when the derivative in `t`
of its coefficient is the divergence in `hasDerivAt_mahlerIntegrand_add_smul`. So no integration of
differential forms is needed.

## Main definitions

* `mahlerHessian φ p`: the real matrix `φ''(x) + φ''(y)` at `p = (x, y)`.
* `mahlerCovector φ p`: the complex vector `ζ̄ = ∇φ(x) - i ∇φ(y)`.
* `mahlerWeight φ p`: the exponential `exp (-(z · ζ̄) / 2)`.
* `mahlerIntegrand φ p`: the weight times the determinant of `φ''(x) + φ''(y)`.
* `mahlerFlux φ ψ p k`: the `k`-th flux of the integrand when `φ` moves in the direction `ψ`.

## Main statements

* `norm_mahlerWeight`: the absolute value of the exponential.
* `mahlerCovector_add_smul`, `mahlerHessian_add_smul`: the vector `ζ̄` and the matrix
  `φ''(x) + φ''(y)` are linear in `φ`.
* `differentiableAt_mahlerFlux`: the fluxes are differentiable.
* `hasDerivAt_mahlerIntegrand_add_smul`: along a line `φ + s ψ` of functions the derivative of the
  integrand is the divergence of the fluxes. This is the closedness of the contour form.

## References

* B. Berndtsson, *Complex integrals and Kuperberg's proof of the Bourgain-Milman theorem*,
  arXiv:2008.00838v4
-/

@[expose] public section

open scoped Gradient RealInnerProductSpace

variable {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
  (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- The matrix `φ''(x) + φ''(y)` at `p = (x, y)`, in the standard basis. Its entry at `(j, k)` is
`∂ₖ∂ⱼφ(x) + ∂ₖ∂ⱼφ(y)`, where `∂ₖ∂ⱼφ` is the `j`-th coordinate of the derivative of the gradient `∇φ`
in the direction of the `k`-th basis vector. -/
noncomputable def mahlerHessian : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (∇ φ) p.1 (EuclideanSpace.single k 1) j +
    fderiv ℝ (∇ φ) p.2 (EuclideanSpace.single k 1) j

/-- The entries of the matrix `φ''(x) + φ''(y)`. -/
theorem mahlerHessian_apply (j k : Fin d) :
    mahlerHessian φ p j k = fderiv ℝ (∇ φ) p.1 (EuclideanSpace.single k 1) j +
      fderiv ℝ (∇ φ) p.2 (EuclideanSpace.single k 1) j := rfl

/-- The matrix `φ''(x) + φ''(y)` acts on vectors as the sum of the derivatives of `∇φ` at `x` and at
`y`. -/
theorem mahlerHessian_mulVec (v : EuclideanSpace ℝ (Fin d)) :
    (mahlerHessian φ p).mulVec v.ofLp =
      (fderiv ℝ (∇ φ) p.1 v + fderiv ℝ (∇ φ) p.2 v).ofLp := by
  ext j
  have hcoord (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      ∑ k, L (EuclideanSpace.single k 1) j * v k = L v j := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp [mul_comm]
  simp [Matrix.mulVec, dotProduct, mahlerHessian_apply, add_mul, Finset.sum_add_distrib, hcoord]

/-- The vector `ζ̄ = ∇φ(x) - i ∇φ(y)` of `ℂᵈ` at `p = (x, y)`: the conjugate of `ζ = ξ + i η` at the
point of the contour `ξ = ∇φ(x)`, `η = ∇φ(y)` over `(x, y)`. -/
noncomputable def mahlerCovector (j : Fin d) : ℂ :=
  (∇ φ p.1 j : ℂ) - Complex.I * (∇ φ p.2 j : ℂ)

/-- The coordinates of the vector `∇φ(x) - i ∇φ(y)`. -/
theorem mahlerCovector_apply (j : Fin d) :
    mahlerCovector φ p j = (∇ φ p.1 j : ℂ) - Complex.I * (∇ φ p.2 j : ℂ) := rfl

/-- The real part of the dot product `z · ζ̄` is `x · ∇φ(x) + y · ∇φ(y)`. -/
theorem re_sum_mul_mahlerCovector :
    (∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * mahlerCovector φ p j).re =
      ⟪∇ φ p.1, p.1⟫ + ⟪∇ φ p.2, p.2⟫ := by
  rw [Complex.re_sum, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mahlerCovector_apply]

/-- The exponential `exp (-(z · ζ̄) / 2)` at `p = (x, y)`, with `z = x + i y` and
`ζ̄ = ∇φ(x) - i ∇φ(y)`. The dot product `z · ζ̄ = ∑ⱼ zⱼ ζ̄ⱼ` is bilinear: nothing is conjugated
beside what `ζ̄` shows. -/
noncomputable def mahlerWeight : ℂ :=
  Complex.exp (-(1 / 2) * ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * mahlerCovector φ p j)

/-- The exponential `exp (-(z · ζ̄) / 2)`, written out. -/
theorem mahlerWeight_apply :
    mahlerWeight φ p = Complex.exp
      (-(1 / 2) * ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * mahlerCovector φ p j) := rfl

/-- The absolute value of the exponential `exp (-(z · ζ̄) / 2)` is
`exp (-(x · ∇φ(x) + y · ∇φ(y)) / 2)`. -/
theorem norm_mahlerWeight :
    ‖mahlerWeight φ p‖ = Real.exp (-(⟪∇ φ p.1, p.1⟫ + ⟪∇ φ p.2, p.2⟫) / 2) := by
  have hhalf : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  rw [mahlerWeight_apply, Complex.norm_exp, hhalf, Complex.re_ofReal_mul,
    re_sum_mul_mahlerCovector]
  ring_nf

/-- The integrand `exp (-(z · ζ̄) / 2) det (φ''(x) + φ''(y))` at `p = (x, y)`.

By Remark 1 of Berndtsson's paper (p. 6), `ω = (1 / 2) ∑ⱼₖ (φⱼₖ(x) + φⱼₖ(y)) dxⱼ ∧ dyₖ` on the
contour `Λ`. So `Ω = ωᵈ / d!` is `2⁻ᵈ det (φ''(x) + φ''(y)) dx dy` up to orientation, and the
integral of `exp (-(z · ζ̄) / 2) Ω` over `Λ` is, up to orientation, `2⁻ᵈ` times the integral of this
function over `ℝᵈ × ℝᵈ`. -/
noncomputable def mahlerIntegrand : ℂ :=
  mahlerWeight φ p * ((mahlerHessian φ p).det : ℂ)

/-- The integrand as the product of the exponential and the determinant. -/
theorem mahlerIntegrand_apply :
    mahlerIntegrand φ p = mahlerWeight φ p * ((mahlerHessian φ p).det : ℂ) := rfl

/-- The `k`-th flux of the integrand at `p = (x, y)` when `φ` moves in the direction `ψ`:
`exp (-(z · ζ̄) / 2) ∑ⱼ adj(V)ₖⱼ δⱼ`, where `V = φ''(x) + φ''(y)`, `adj(V)` is its adjugate, and
`δ = ∇ψ(x) - i ∇ψ(y)` is the velocity of `ζ̄`. -/
noncomputable def mahlerFlux (k : Fin d) : ℂ :=
  mahlerWeight φ p * ∑ j, ((mahlerHessian φ p).adjugate k j : ℂ) * mahlerCovector ψ p j

/-- The `k`-th flux, written out. -/
theorem mahlerFlux_apply (k : Fin d) :
    mahlerFlux φ ψ p k =
      mahlerWeight φ p * ∑ j, ((mahlerHessian φ p).adjugate k j : ℂ) * mahlerCovector ψ p j := rfl

variable {φ ψ}

/-! ### Linearity in the function -/

/-- The covector `ζ̄` is linear in the function. -/
theorem mahlerCovector_add_smul (hφx : DifferentiableAt ℝ φ p.1)
    (hφy : DifferentiableAt ℝ φ p.2) (hψx : DifferentiableAt ℝ ψ p.1)
    (hψy : DifferentiableAt ℝ ψ p.2) (s : ℝ) :
    mahlerCovector (φ + s • ψ) p = mahlerCovector φ p + s • mahlerCovector ψ p := by
  ext j
  simp only [mahlerCovector_apply, gradient_add hφx (hψx.const_smul s),
    gradient_add hφy (hψy.const_smul s), gradient_const_smul, conj_trivial, PiLp.add_apply,
    PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The matrix `φ''(x) + φ''(y)` is linear in the function. -/
theorem mahlerHessian_add_smul (hφx : ContDiffAt ℝ 2 φ p.1) (hφy : ContDiffAt ℝ 2 φ p.2)
    (hψx : ContDiffAt ℝ 2 ψ p.1) (hψy : ContDiffAt ℝ 2 ψ p.2) (s : ℝ) :
    mahlerHessian (φ + s • ψ) p = mahlerHessian φ p + s • mahlerHessian ψ p := by
  ext j k
  simp only [mahlerHessian_apply, fderiv_gradient_add (g := s • ψ) hφx (hψx.const_smul s),
    fderiv_gradient_add (g := s • ψ) hφy (hψy.const_smul s), fderiv_gradient_const_smul,
    add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-! ### The operators `Dₖ = ∂/∂xₖ + i ∂/∂yₖ` -/

/-- The value of `Dₖ = ∂/∂xₖ + i ∂/∂yₖ` on a function with the derivative `L`. -/
private noncomputable def contourDeriv (k : Fin d) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun L := L (EuclideanSpace.single k 1, 0) + Complex.I * L (0, EuclideanSpace.single k 1)
  map_add' L M := by
    simp only [add_apply]
    ring
  map_smul' c L := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The operator `Dₖ`, written out. -/
private lemma contourDeriv_apply (k : Fin d)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :
    contourDeriv k L =
      L (EuclideanSpace.single k 1, 0) + Complex.I * L (0, EuclideanSpace.single k 1) := rfl

/-- The coordinates of `z = x + i y` satisfy `Dₖ zⱼ = 0`. -/
private lemma exists_hasFDerivAt_coord (j : Fin d) :
    ∃ L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (q.1 j : ℂ) + Complex.I * (q.2 j : ℂ)) L p ∧ ∀ k, contourDeriv k L = 0 := by
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ := Complex.ofRealCLM ∘L EuclideanSpace.proj j
  refine ⟨_, (π.hasFDerivAt.comp p hasFDerivAt_fst).add
    ((π.hasFDerivAt.comp p hasFDerivAt_snd).const_mul Complex.I), fun k ↦ ?_⟩
  simp [contourDeriv_apply, π, ← mul_assoc]

/-- The covector `ζ̄` satisfies `Dₖ ζ̄ⱼ = Vⱼₖ`, where `V = φ''(x) + φ''(y)`. -/
private lemma exists_hasFDerivAt_mahlerCovector (hφx : ContDiffAt ℝ 2 φ p.1)
    (hφy : ContDiffAt ℝ 2 φ p.2) (j : Fin d) :
    ∃ L, HasFDerivAt (fun q ↦ mahlerCovector φ q j) L p ∧
      ∀ k, contourDeriv k L = mahlerHessian φ p j k := by
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ := Complex.ofRealCLM ∘L EuclideanSpace.proj j
  have hgx := (hφx.differentiableAt_gradient le_rfl).hasFDerivAt
  have hgy := (hφy.differentiableAt_gradient le_rfl).hasFDerivAt
  simp only [mahlerCovector_apply]
  refine ⟨_, (π.hasFDerivAt.comp p (hgx.comp p hasFDerivAt_fst)).sub
    ((π.hasFDerivAt.comp p (hgy.comp p hasFDerivAt_snd)).const_mul Complex.I), fun k ↦ ?_⟩
  simp [contourDeriv_apply, π, mahlerHessian_apply, ← mul_assoc]

/-- The derivative of the entries of `φ''(x) + φ''(y)`, by the second derivative of `∇φ`. -/
private lemma exists_hasFDerivAt_mahlerHessian (hφx : ContDiffAt ℝ 3 φ p.1)
    (hφy : ContDiffAt ℝ 3 φ p.2) (j m : Fin d) :
    ∃ L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (fun q ↦ mahlerHessian φ q j m) L p ∧
      ∀ v, L v = fderiv ℝ (fderiv ℝ (∇ φ)) p.1 v.1 (EuclideanSpace.single m 1) j +
        fderiv ℝ (fderiv ℝ (∇ φ)) p.2 v.2 (EuclideanSpace.single m 1) j := by
  let π : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    EuclideanSpace.proj j ∘L ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single m 1)
  have hg {x : EuclideanSpace ℝ (Fin d)} (hx : ContDiffAt ℝ 3 φ x) :
      HasFDerivAt (fderiv ℝ (∇ φ)) (fderiv ℝ (fderiv ℝ (∇ φ)) x) x :=
    (((hx.gradient_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  simp only [mahlerHessian_apply]
  exact ⟨_, (π.hasFDerivAt.comp p ((hg hφx).comp p hasFDerivAt_fst)).add
    (π.hasFDerivAt.comp p ((hg hφy).comp p hasFDerivAt_snd)), fun v ↦ by simp [π]⟩

/-- The exponential satisfies `Dₖ exp (-(z · ζ̄) / 2) = -(1 / 2) exp (-(z · ζ̄) / 2) ∑ⱼ zⱼ Vⱼₖ`. -/
private lemma exists_hasFDerivAt_mahlerWeight (hφx : ContDiffAt ℝ 2 φ p.1)
    (hφy : ContDiffAt ℝ 2 φ p.2) :
    ∃ L, HasFDerivAt (fun q ↦ mahlerWeight φ q) L p ∧ ∀ k, contourDeriv k L = mahlerWeight φ p *
      (-(1 / 2) * ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * (mahlerHessian φ p j k : ℂ)) := by
  choose U hU hUd using exists_hasFDerivAt_coord p
  choose C hC hCd using exists_hasFDerivAt_mahlerCovector p hφx hφy
  simp only [mahlerWeight_apply]
  refine ⟨_, ((HasFDerivAt.fun_sum fun j _ ↦ (hU j).mul (hC j)).const_mul (-(1 / 2))).cexp,
    fun k ↦ ?_⟩
  simp [hUd, hCd]

/-- The divergence of the adjugate of `V = φ''(x) + φ''(y)` is zero: `∑ₖ Dₖ adj(V)ₖⱼ = 0`. -/
private lemma exists_hasFDerivAt_adjugate_mahlerHessian (hφx : ContDiffAt ℝ 3 φ p.1)
    (hφy : ContDiffAt ℝ 3 φ p.2) :
    ∃ L : Fin d → Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ,
      (∀ k j, HasFDerivAt (fun q ↦ ((mahlerHessian φ q).adjugate k j : ℂ)) (L k j) p) ∧
      ∀ j, ∑ k, contourDeriv k (L k j) = 0 := by
  choose H hH hHv using exists_hasFDerivAt_mahlerHessian p hφx hφy
  refine ⟨_, fun k j ↦ Complex.ofRealCLM.hasFDerivAt.comp p
    (.matrix_adjugate_apply_erase k j fun l _ ↦ hH l), fun j ↦ ?_⟩
  have hsymm {x : EuclideanSpace ℝ (Fin d)} (hx : ContDiffAt ℝ 3 φ x) :
      IsSymmSndFDerivAt ℝ (∇ φ) x :=
    (hx.gradient_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)
  have hzero := Matrix.sum_adjugate_updateRow_smul_eq_zero (mahlerHessian φ p)
    (fun l m k ↦ contourDeriv k (Complex.ofRealCLM ∘L H l m)) j fun l _ m k ↦ by
      simp [contourDeriv_apply, hHv, (hsymm hφx).eq (EuclideanSpace.single k 1),
        (hsymm hφy).eq (EuclideanSpace.single k 1)]
  simpa [ContinuousLinearMap.comp_finsetSum, LinearMap.map_smul_of_tower] using hzero

/-! ### The two sides of the closedness identity -/

/-- The fluxes are differentiable, and their divergence `∑ₖ Dₖ Fₖ` is
`exp (-(z · ζ̄) / 2) (tr (adj(V) ψ'') - (1 / 2) det V (z · δ))`, where `V = φ''(x) + φ''(y)`,
`ψ''` stands for `ψ''(x) + ψ''(y)` and `δ = ∇ψ(x) - i ∇ψ(y)`. -/
private lemma exists_hasFDerivAt_mahlerFlux (hφx : ContDiffAt ℝ 3 φ p.1)
    (hφy : ContDiffAt ℝ 3 φ p.2) (hψx : ContDiffAt ℝ 2 ψ p.1) (hψy : ContDiffAt ℝ 2 ψ p.2) :
    ∃ L : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ,
      (∀ k, HasFDerivAt (fun q ↦ mahlerFlux φ ψ q k) (L k) p) ∧
      ∑ k, contourDeriv k (L k) = mahlerWeight φ p *
        (∑ k, ∑ j, ((mahlerHessian φ p).adjugate k j : ℂ) * (mahlerHessian ψ p j k : ℂ) -
          1 / 2 * (((mahlerHessian φ p).det : ℂ) *
            ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * mahlerCovector ψ p j)) := by
  obtain ⟨W, hW, hWd⟩ := exists_hasFDerivAt_mahlerWeight p (hφx.of_le (by norm_num))
    (hφy.of_le (by norm_num))
  obtain ⟨N, hN, hNd⟩ := exists_hasFDerivAt_adjugate_mahlerHessian p hφx hφy
  choose C hC hCd using exists_hasFDerivAt_mahlerCovector p hψx hψy
  simp only [mahlerFlux_apply]
  refine ⟨_, fun k ↦ hW.mul (HasFDerivAt.fun_sum fun j _ ↦ (hN k j).mul (hC j)), ?_⟩
  have hdiv : ∑ k, ∑ j, mahlerCovector ψ p j * contourDeriv k (N k j) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hNd]
  have hadj : ∑ k, (∑ j, ((mahlerHessian φ p).adjugate k j : ℂ) * mahlerCovector ψ p j) *
      ∑ l, ((p.1 l : ℂ) + Complex.I * (p.2 l : ℂ)) * (mahlerHessian φ p l k : ℂ) =
      ((mahlerHessian φ p).det : ℂ) *
        ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * mahlerCovector ψ p j := by
    have h := Matrix.adjugate_mulVec_dotProduct_vecMul
      (Complex.ofRealHom.mapMatrix (mahlerHessian φ p))
      (fun j ↦ (p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) (mahlerCovector ψ p)
    rw [← RingHom.map_adjugate, ← RingHom.map_det] at h
    simpa [dotProduct, Matrix.mulVec, Matrix.vecMul] using h
  rw [← hadj]
  simp only [map_add, map_smul, map_sum, smul_eq_mul, hCd, hWd, Finset.sum_add_distrib, mul_add,
    ← Finset.mul_sum, hdiv, mul_zero, add_zero, mul_sub]
  rw [sub_eq_add_neg, add_right_inj, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The derivative of the integrand when `φ` moves in the direction `ψ`, in the form of
`exists_hasFDerivAt_mahlerFlux`. -/
private lemma hasDerivAt_mahlerIntegrand_aux (hφx : ContDiffAt ℝ 2 φ p.1)
    (hφy : ContDiffAt ℝ 2 φ p.2) (hψx : ContDiffAt ℝ 2 ψ p.1) (hψy : ContDiffAt ℝ 2 ψ p.2)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mahlerIntegrand (φ + s • ψ) p)
      (mahlerWeight (φ + t • ψ) p *
        (∑ k, ∑ j, ((mahlerHessian (φ + t • ψ) p).adjugate k j : ℂ) * (mahlerHessian ψ p j k : ℂ) -
          1 / 2 * (((mahlerHessian (φ + t • ψ) p).det : ℂ) *
            ∑ j, ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)) * mahlerCovector ψ p j))) t := by
  have hC (j : Fin d) :
      HasDerivAt (fun s : ℝ ↦ mahlerCovector (φ + s • ψ) p j) (mahlerCovector ψ p j) t := by
    simp only [mahlerCovector_add_smul p (hφx.differentiableAt two_ne_zero)
      (hφy.differentiableAt two_ne_zero) (hψx.differentiableAt two_ne_zero)
      (hψy.differentiableAt two_ne_zero), Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (mahlerCovector ψ p j)).const_add
      (mahlerCovector φ p j)
  have hH (i j : Fin d) :
      HasDerivAt (fun s : ℝ ↦ mahlerHessian (φ + s • ψ) p i j) (mahlerHessian ψ p i j) t := by
    simp only [mahlerHessian_add_smul p hφx hφy hψx hψy, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    simpa using ((hasDerivAt_id t).mul_const (mahlerHessian ψ p i j)).const_add
      (mahlerHessian φ p i j)
  have hW := ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hC j).const_mul ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ))).const_mul (-(1 / 2))).cexp
  have hD := (HasFDerivAt.matrix_det fun i j ↦ (hH i j).hasFDerivAt).hasDerivAt.ofReal_comp
  simp only [mahlerIntegrand_apply, mahlerWeight_apply]
  refine (hW.mul hD).congr_deriv ?_
  rw [Finset.sum_comm (f := fun k j ↦ ((mahlerHessian (φ + t • ψ) p).adjugate k j : ℂ) *
    (mahlerHessian ψ p j k : ℂ))]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    one_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  ring

/-- The fluxes for `φ` in the direction `ψ` are differentiable at `(x, y)` where, at `x` and at `y`,
`φ` is `C³` and `ψ` is `C²`. So the derivatives of the fluxes in
`hasDerivAt_mahlerIntegrand_add_smul` are true ones. -/
theorem differentiableAt_mahlerFlux (hφx : ContDiffAt ℝ 3 φ p.1) (hφy : ContDiffAt ℝ 3 φ p.2)
    (hψx : ContDiffAt ℝ 2 ψ p.1) (hψy : ContDiffAt ℝ 2 ψ p.2) (k : Fin d) :
    DifferentiableAt ℝ (fun q ↦ mahlerFlux φ ψ q k) p := by
  obtain ⟨F, hF, -⟩ := exists_hasFDerivAt_mahlerFlux p hφx hφy hψx hψy
  exact (hF k).differentiableAt

/-- **The contour form is closed** (B. Berndtsson, *Complex integrals and Kuperberg's proof of the
Bourgain-Milman theorem*, p. 3: `Ω` remains closed after multiplication by any holomorphic function
of `z, ζ̄`): the form `exp (-(z · ζ̄) / 2) Ω` is closed along the contours of the functions
`φ + s ψ`. With `ψ = φ₁ - φ` these are the functions `s φ₁ + (1 - s) φ` of the paper (p. 5).

The statement is written in the coordinates `x, y, s`, at one point `p = (x, y)` and at `s = t`.
With `Dₖ = ∂/∂xₖ + i ∂/∂yₖ`, the derivative in `s` of
`exp (-(z · ζ̄) / 2) det ((φ + s ψ)''(x) + (φ + s ψ)''(y))` is the divergence `∑ₖ Dₖ Fₖ`, where `Fₖ`
is the `k`-th flux for `φ + t ψ` in the direction `ψ`. The fluxes are differentiable by
`differentiableAt_mahlerFlux`. At `x` and at `y`, `ψ` is `C²` and the one function `φ + t ψ` is
`C³`; so `φ` is `C²` there. Of the holomorphic functions of the paper only the exponential is
taken. -/
theorem hasDerivAt_mahlerIntegrand_add_smul {t : ℝ}
    (hψx : ContDiffAt ℝ 2 ψ p.1) (hψy : ContDiffAt ℝ 2 ψ p.2)
    (hx : ContDiffAt ℝ 3 (φ + t • ψ) p.1) (hy : ContDiffAt ℝ 3 (φ + t • ψ) p.2) :
    HasDerivAt (fun s : ℝ ↦ mahlerIntegrand (φ + s • ψ) p)
      (∑ k, (fderiv ℝ (fun q ↦ mahlerFlux (φ + t • ψ) ψ q k) p (EuclideanSpace.single k 1, 0) +
        Complex.I * fderiv ℝ (fun q ↦ mahlerFlux (φ + t • ψ) ψ q k) p
          (0, EuclideanSpace.single k 1))) t := by
  have hφ {x : EuclideanSpace ℝ (Fin d)} (h : ContDiffAt ℝ 3 (φ + t • ψ) x)
      (hψ : ContDiffAt ℝ 2 ψ x) : ContDiffAt ℝ 2 φ x := by
    simpa using (h.of_le (by norm_num)).sub (hψ.const_smul t)
  obtain ⟨F, hF, hsum⟩ := exists_hasFDerivAt_mahlerFlux p hx hy hψx hψy
  refine (hasDerivAt_mahlerIntegrand_aux p (hφ hx hψx) (hφ hy hψy) hψx hψy t).congr_deriv ?_
  rw [← hsum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(hF k).fderiv, contourDeriv_apply]
