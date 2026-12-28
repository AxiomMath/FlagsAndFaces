module

public import Challenge.FlagsAndFaces
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Analysis.LocallyConvex.Polar

/-!
# The polar of a set in Euclidean space

This file holds the basic properties of `Convex.polarSet P`, the set of the points `y` with
`⟪x, y⟫ ≤ 1` for every `x ∈ P`.

## Main statements

* `Convex.mem_polarSet`: membership in the polar.
* `Convex.convex_polarSet`: the polar is convex.
* `Convex.polarSet_smul`: the polar of `c • P` is `c⁻¹ • polarSet P`.
* `Convex.polarSet_eq_polar`: for a set that is symmetric about the origin, the polar is Mathlib's
  absolute polar `LinearMap.polar` for the inner product.
-/

public section

open scoped Pointwise

namespace Convex

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)}

/-- A point `y` lies in the polar of `P` when `⟪x, y⟫ ≤ 1` for every `x ∈ P`. -/
@[simp]
theorem mem_polarSet : y ∈ polarSet P ↔ ∀ x ∈ P, inner ℝ x y ≤ 1 :=
  Iff.rfl

/-- For a set `P` that is symmetric about the origin, `Convex.polarSet P` is the absolute polar
`LinearMap.polar` of `P` for the inner product: the bound `⟪x, y⟫ ≤ 1` for every `x ∈ P` then gives
`|⟪x, y⟫| ≤ 1` for every `x ∈ P`. -/
theorem polarSet_eq_polar (h : ∀ x ∈ P, -x ∈ P) :
    polarSet P = (innerₗ (EuclideanSpace ℝ (Fin d))).polar P := by
  ext y
  simp only [mem_polarSet, LinearMap.polar_mem_iff, innerₗ_apply_apply, Real.norm_eq_abs, abs_le']
  refine ⟨fun hy x hx ↦ ⟨hy x hx, ?_⟩, fun hy x hx ↦ (hy x hx).1⟩
  simpa using hy (-x) (h x hx)

variable (P)

/-- The polar of any set is convex: it is an intersection of half-spaces. -/
theorem convex_polarSet : Convex ℝ (polarSet P) := by
  have h : polarSet P = ⋂ x ∈ P, {y | innerₛₗ ℝ x y ≤ 1} := by
    ext
    simp
  rw [h]
  exact convex_iInter₂ fun x _ ↦ convex_halfSpace_le (innerₛₗ ℝ x).isLinear 1

/-- Scaling a set by `c ≠ 0` scales its polar by `c⁻¹`. -/
theorem polarSet_smul {c : ℝ} (hc : c ≠ 0) : polarSet (c • P) = c⁻¹ • polarSet P := by
  ext y
  simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc), Set.mem_smul_set,
    real_inner_smul_left, real_inner_smul_right]

end Convex
