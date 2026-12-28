module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Determinant

/-!
# Derivatives of determinants and adjugates

Let `A` be a square matrix whose entries are differentiable functions on a normed space over a
nontrivially normed field. This file gives the derivative of its determinant and of the entries of
its adjugate, in terms of the derivatives of the entries of `A`. For the determinant it also gives
the derivative in terms of the derivative of `A` as a matrix-valued function.

## Main statements

* `HasFDerivAt.matrix_det`: **Jacobi's formula** for the derivative of the determinant, by entries.
* `HasFDerivAt.matrix_det_trace`: Jacobi's formula with the derivative written as a trace.
* `HasFDerivAt.matrix_adjugate_apply_erase`: the derivative of an entry of the adjugate.
-/

public section

variable {𝕜 E n : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype n] [DecidableEq n] {A : E → Matrix n n 𝕜} {A' : n → n → E →L[𝕜] 𝕜} {x : E}

/-- **Jacobi's formula**: the derivative of `det A` is `∑ᵢⱼ adj(A)ⱼᵢ A'ᵢⱼ`. -/
theorem HasFDerivAt.matrix_det (h : ∀ i j, HasFDerivAt (fun y ↦ A y i j) (A' i j) x) :
    HasFDerivAt (fun y ↦ (A y).det) (∑ i, ∑ j, (A x).adjugate j i • A' i j) x := by
  have hdet : Continuous fun M : n → n → 𝕜 ↦ (Matrix.of M).det := by fun_prop
  let f : ContinuousMultilinearMap 𝕜 (fun _ : n ↦ n → 𝕜) 𝕜 :=
    ⟨(Pi.basisFun 𝕜 n).det.toMultilinearMap, hdet.congr fun M ↦ (Pi.basisFun_det_apply M).symm⟩
  have hf (M : n → n → 𝕜) : f M = (Matrix.of M).det := by
    rw [← ContinuousMultilinearMap.coe_coe, AlternatingMap.coe_multilinearMap,
      Pi.basisFun_det_apply]
  have hof (y : E) : Matrix.of (fun i j ↦ A y i j) = A y := by
    ext
    simp
  have hrow (i : n) (b : n → 𝕜) :
      f (Function.update (fun i j ↦ A x i j) i b) = ∑ j, (A x).adjugate j i * b j := by
    have hupdate : Matrix.of (Function.update (fun i j ↦ A x i j) i b) = (A x).updateRow i b := by
      ext a c
      simp [Matrix.updateRow_apply, Function.update_apply, ite_apply]
    rw [hf, hupdate, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose]
    simp [Matrix.mulVec, dotProduct]
  have key := HasFDerivAt.multilinear_comp f (g := fun i y j ↦ A y i j)
    fun i ↦ hasFDerivAt_pi.2 (h i)
  simp only [hf, hof] at key
  refine key.congr_fderiv ?_
  ext v
  simp [hrow]

/-- **Jacobi's formula** for a matrix-valued function `A` with the derivative `B`: the derivative of
`det A` is `v ↦ tr (adj(A) (B v))`. -/
theorem HasFDerivAt.matrix_det_trace {B : E →L[𝕜] Matrix n n 𝕜} (h : HasFDerivAt A B x) :
    HasFDerivAt (fun y ↦ (A y).det)
      (⟨Matrix.traceLinearMap n 𝕜 𝕜 ∘ₗ LinearMap.mulLeft 𝕜 (A x).adjugate,
        by simpa [Function.comp_def] using (continuous_const_mul (A x).adjugate).matrix_trace⟩ ∘L
          B) x := by
  let entry (i j : n) : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
    { toFun M := M i j
      map_add' := by simp
      map_smul' := by simp
      cont := by fun_prop }
  have entry_apply (i j : n) (M : Matrix n n 𝕜) : entry i j M = M i j := rfl
  have hentry (i j : n) : HasFDerivAt (fun y ↦ A y i j) (entry i j ∘L B) x := by
    -- The chain rule asks for a norm on the matrices; the statement needs their topology only.
    let _ : NormedAddCommGroup (Matrix n n 𝕜) := Matrix.normedAddCommGroup
    let _ : NormedSpace 𝕜 (Matrix n n 𝕜) := Matrix.normedSpace
    exact (entry i j).hasFDerivAt.comp x h
  refine (HasFDerivAt.matrix_det hentry).congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]
  simp [entry_apply, Matrix.trace, Matrix.mul_apply]

/-- The derivative of an entry of the adjugate: `adj(A)ₖⱼ` is the determinant of `A` with its row
`j` replaced by the `k`-th basis vector, so Jacobi's formula applies to it. The row `j` of `A` does
not enter `adj(A)ₖⱼ`, and only the entries of the other rows are assumed to be differentiable. -/
theorem HasFDerivAt.matrix_adjugate_apply_erase (k j : n)
    (h : ∀ l ≠ j, ∀ m, HasFDerivAt (fun y ↦ A y l m) (A' l m) x) :
    HasFDerivAt (fun y ↦ (A y).adjugate k j)
      (∑ l ∈ Finset.univ.erase j, ∑ m,
        ((A x).updateRow j (Pi.single k 1)).adjugate m l • A' l m) x := by
  simp only [Matrix.adjugate_apply _ k j]
  refine (HasFDerivAt.matrix_det (A := fun y ↦ (A y).updateRow j (Pi.single k 1))
    (A' := fun l m ↦ if l = j then 0 else A' l m) fun l m ↦ ?_).congr_fderiv ?_
  · split_ifs with hl
    · subst hl
      simpa using hasFDerivAt_const _ _
    · simpa [Matrix.updateRow_ne hl] using h l hl m
  · rw [← Finset.sum_erase _ (a := j) (by simp)]
    exact Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
