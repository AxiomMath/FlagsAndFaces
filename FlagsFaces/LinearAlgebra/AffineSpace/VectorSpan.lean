module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear maps that are constant on a set, and the direction of the set

The direction of a set `s` in a module is `vectorSpan k s`, the span of the differences of its
points. A linear map is constant on `s` exactly if it vanishes on this direction.

## Main statements

* `LinearMap.vectorSpan_le_ker_iff`: a linear map vanishes on the direction of `s` if and only if it
  is constant on `s`.
* `finrank_span_eq_finrank_vectorSpan_add_one`: if a linear map has a constant nonzero value on `s`,
  then the span of `s` has one dimension more than the direction of `s`.
-/

public section

open Module

/-- A linear map vanishes on the direction of `s` if and only if it is constant on `s`. -/
theorem LinearMap.vectorSpan_le_ker_iff {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : Set V} {m : V →ₗ[k] W} :
    vectorSpan k s ≤ m.ker ↔ ∀ x ∈ s, ∀ y ∈ s, m x = m y := by
  simp [vectorSpan_def, Submodule.span_le, Set.vsub_subset_iff, sub_eq_zero]

/-- If a linear map has the constant value `a ≠ 0` on a nonempty set `s`, then the span of `s` has
one dimension more than the direction of `s`. For a linear functional the hypothesis says that `s`
lies in an affine hyperplane that avoids the origin. -/
theorem finrank_span_eq_finrank_vectorSpan_add_one {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {s : Set V} {φ : V →ₗ[K] W} {a : W}
    (ha : a ≠ 0) (hφ : ∀ x ∈ s, φ x = a) (hs : s.Nonempty)
    [FiniteDimensional K (Submodule.span K s)] :
    finrank K (Submodule.span K s) = finrank K (vectorSpan K s) + 1 := by
  obtain ⟨x, hx⟩ := hs
  have hle : vectorSpan K s ≤ Submodule.span K s := by
    rw [vectorSpan_def, Submodule.span_le, Set.vsub_subset_iff]
    exact fun y hy z hz ↦ sub_mem (Submodule.subset_span hy) (Submodule.subset_span hz)
  have hsup : vectorSpan K s ⊔ Submodule.span K {x} = Submodule.span K s := by
    refine le_antisymm (sup_le hle (Submodule.span_mono (Set.singleton_subset_iff.2 hx))) ?_
    refine Submodule.span_le.2 fun y hy ↦ ?_
    rw [← sub_add_cancel y x]
    exact Submodule.add_mem_sup (vsub_mem_vectorSpan K hy hx) (Submodule.mem_span_singleton_self x)
  have hφx : φ x ≠ 0 := by rwa [hφ x hx]
  have hx0 : x ≠ 0 := fun h ↦ hφx (by rw [h, map_zero])
  have hker : vectorSpan K s ≤ φ.ker :=
    LinearMap.vectorSpan_le_ker_iff.2 fun y hy z hz ↦ (hφ y hy).trans (hφ z hz).symm
  have hdisj : Disjoint (vectorSpan K s) (Submodule.span K {x}) :=
    Submodule.disjoint_span_singleton_of_notMem fun h ↦ hφx (hker h)
  have hfin : FiniteDimensional K (vectorSpan K s) := Submodule.finiteDimensional_of_le hle
  have h := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan K s) (Submodule.span K {x})
  rwa [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx0] at h
