module

public import Challenge.FlagsAndFaces
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Order.FaceLattice.Flags

/-!
# The vertex of least index in a face

A labeling `v` of the vertices of a polytope `P` by `1, ..., n` picks from each nonempty face `F` of
`P` the vertex `v(F)` of least index. So a complete flag `F_0 ⊂ F_1 ⊂ ... ⊂ F_d = P` has the
vertices `v(F_0), v(F_1), ..., v(F_d)`. This file holds the two definitions and their basic
properties.

## Main definitions

* `leastVertex`: the vertex `v(F)` of least index in `F`.
* `flagVertex`: the vertex `v(F_k)` of the face of dimension `k` in a complete flag.

## Main statements

* `leastVertex_spec`, `leastVertex_mem`: `v(F)` is the vertex of least index in `F`, and so a vertex
  of `P` in `F`.
* `apply_leastVertex_le`: if `f` increases along the labeling, then `v(F)` minimizes `f` on the
  vertices of `P` in `F`.
* `Convex.exists_eq_singleton_of_mem_rankFlags`,
  `Convex.nonempty_inter_extremePoints_of_mem_rankFlags`: in a complete flag of a nonempty set `P`
  of finite dimension, the first nonempty face is a vertex of `P`, and so each later face holds one.
* `flagVertex_mem`, `apply_flagVertex_le`: the properties of `v(F)` for the faces of a flag.

## Implementation notes

* A labeling is an equivalence `v : Fin n ≃ P.extremePoints ℝ`, so `n` is the number of vertices.
  The definitions make sense for any set `P`, whose extreme points are called its vertices here.
* `leastVertex` takes a proof that `F` holds a vertex of `P`, and has no value otherwise. For the
  faces of a complete flag this proof comes from the flag, so `flagVertex` takes the flag and a
  proof that `P` is nonempty.
* A complete flag is an element `C` of `Order.rankFlags faceRank ⊥ ⊤`. There the empty face stands
  in front, so the face `F_k` of dimension `k` is `C (k + 1)`. The sequence `C` is constant from
  `P` on, and so are the vertices `flagVertex v hP hC k`.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Section 2
-/

public section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P F G : Set V} {n : ℕ}

/-! ### The vertex of least index in a set -/

/-- The vertex `v(F)` of a labeling `v` of the vertices of `P`: among the vertices of `P` that lie
in `F`, the one of least index. The argument `h` says that there is one. -/
noncomputable def leastVertex (v : Fin n ≃ P.extremePoints ℝ)
    (h : (F ∩ P.extremePoints ℝ).Nonempty) : V :=
  v (WellFoundedLT.min {i | (v i : V) ∈ F}
    (let ⟨x, hxF, hx⟩ := h; ⟨v.symm ⟨x, hx⟩, by simpa using hxF⟩))

/-- `leastVertex v h` is the vertex `v i` for the least index `i` with `v i ∈ F`. -/
theorem leastVertex_spec (v : Fin n ≃ P.extremePoints ℝ) (h : (F ∩ P.extremePoints ℝ).Nonempty) :
    ∃ i, IsLeast {j | (v j : V) ∈ F} i ∧ leastVertex v h = v i :=
  ⟨_, ⟨wellFounded_lt.min_mem _ _, fun _ hj ↦ WellFoundedLT.min_le hj⟩, rfl⟩

/-- `leastVertex v h` is a vertex of `P` in `F`. -/
theorem leastVertex_mem (v : Fin n ≃ P.extremePoints ℝ) (h : (F ∩ P.extremePoints ℝ).Nonempty) :
    leastVertex v h ∈ F ∩ P.extremePoints ℝ := by
  obtain ⟨m, hm, hmF⟩ := leastVertex_spec v h
  exact hmF ▸ ⟨hm.1, (v m).2⟩

/-- If `F ⊆ G` and the least vertex of `G` lies in `F`, then it is the least vertex of `F`. -/
theorem leastVertex_eq_of_subset (v : Fin n ≃ P.extremePoints ℝ) (hFG : F ⊆ G)
    {hF : (F ∩ P.extremePoints ℝ).Nonempty} {hG : (G ∩ P.extremePoints ℝ).Nonempty}
    (h : leastVertex v hG ∈ F) : leastVertex v hF = leastVertex v hG := by
  obtain ⟨i, hi, hGi⟩ := leastVertex_spec v hG
  obtain ⟨j, hj, hFj⟩ := leastVertex_spec v hF
  rw [hGi] at h
  rw [hFj, hGi, le_antisymm (hj.2 h) (hi.2 (hFG hj.1))]

/-- If `f (v i)` increases with `i`, then `leastVertex v h` minimizes `f` on the vertices of `P` in
`F`. -/
theorem apply_leastVertex_le {α : Type*} [Preorder α] {v : Fin n ≃ P.extremePoints ℝ} {f : V → α}
    (hf : Monotone fun i ↦ f (v i)) {y : V} (hy : y ∈ F ∩ P.extremePoints ℝ) :
    f (leastVertex v ⟨y, hy⟩) ≤ f y := by
  obtain ⟨m, hm, hmF⟩ := leastVertex_spec v ⟨y, hy⟩
  obtain ⟨i, rfl⟩ : ∃ i, (v i : V) = y := ⟨v.symm ⟨y, hy.2⟩, by simp⟩
  exact hmF ▸ hf (hm.2 hy.1)

/-! ### The vertices of a complete flag -/

variable [FiniteDimensional ℝ (vectorSpan ℝ P)] {C : ℕ → Convex.Face P} {k : ℕ}

namespace Convex

/-- In a complete flag of a nonempty set `P` of finite dimension, the face after the empty one is an
extreme point of `P`. -/
theorem exists_eq_singleton_of_mem_rankFlags (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) : ∃ x ∈ P.extremePoints ℝ, (C 1 : Set V) = {x} := by
  have hrk : faceRank (C 1) = 1 := by
    simpa [faceRank_top hP] using Order.rk_apply_of_mem_rankFlags hC (i := 1)
  have hne : (C 1 : Set V).Nonempty :=
    Face.nonempty_iff_ne_bot.2 fun h ↦ by simp [faceRank_eq_zero.2 h] at hrk
  rw [faceRank_of_nonempty hne, Nat.add_eq_right] at hrk
  have hfin := Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ (C 1).2.subset)
  exact (C 1).2.isExtreme.exists_eq_singleton_of_polytopeDim_eq_zero hne hrk

/-- In a complete flag of a nonempty set `P` of finite dimension, each face after the empty one
holds an extreme point of `P`. -/
theorem nonempty_inter_extremePoints_of_mem_rankFlags (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) (k : ℕ) :
    ((C (k + 1) : Set V) ∩ P.extremePoints ℝ).Nonempty := by
  obtain ⟨x, hx, hCx⟩ := exists_eq_singleton_of_mem_rankFlags hP hC
  have hle : C 1 ≤ C (k + 1) := Order.monotone_of_mem_rankFlags hC (Nat.le_add_left 1 k)
  exact ⟨x, hle (hCx.superset (Set.mem_singleton x)), hx⟩

end Convex

open Convex

/-- The vertex `v(F_k)` of a labeling `v` of the vertices of `P` and a complete flag
`F_0 ⊂ F_1 ⊂ ... ⊂ F_d = P`: among the vertices of `P` in the face `F_k`, the one of least index.
The flag is given by the sequence `C` with `F_k = C (k + 1)`, and `F_k = P` for `k` larger than the
dimension of `P`. -/
noncomputable def flagVertex (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) (k : ℕ) : V :=
  leastVertex v (nonempty_inter_extremePoints_of_mem_rankFlags hP hC k)

/-- If `F` is the face `F_k = C (k + 1)` of the flag, then `flagVertex v hP hC k` is the vertex of
least index in `F`. -/
theorem flagVertex_eq_leastVertex (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) (hF : (F ∩ P.extremePoints ℝ).Nonempty)
    (h : (C (k + 1) : Set V) = F) : flagVertex v hP hC k = leastVertex v hF := by
  subst h
  rfl

/-- `flagVertex v hP hC k` is a vertex of `P` in the face `F_k = C (k + 1)`. -/
theorem flagVertex_mem (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) (k : ℕ) :
    flagVertex v hP hC k ∈ (C (k + 1) : Set V) ∩ P.extremePoints ℝ :=
  leastVertex_mem v _

/-- If the vertex `v(F_{k+1})` lies in `F_k`, then it is `v(F_k)`. -/
theorem flagVertex_eq_flagVertex_add_one {v : Fin n ≃ P.extremePoints ℝ} {hP : P.Nonempty}
    {hC : C ∈ Order.rankFlags faceRank ⊥ ⊤}
    (h : flagVertex v hP hC (k + 1) ∈ (C (k + 1) : Set V)) :
    flagVertex v hP hC k = flagVertex v hP hC (k + 1) :=
  leastVertex_eq_of_subset v (Order.monotone_of_mem_rankFlags hC (Nat.le_succ (k + 1))) h

/-- If `f (v i)` increases with `i`, then `flagVertex v hP hC k` minimizes `f` on the vertices of
`P` in the face `F_k = C (k + 1)`. -/
theorem apply_flagVertex_le {α : Type*} [Preorder α] {v : Fin n ≃ P.extremePoints ℝ} {f : V → α}
    (hf : Monotone fun i ↦ f (v i)) (hP : P.Nonempty) (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤)
    {y : V} (hy : y ∈ (C (k + 1) : Set V) ∩ P.extremePoints ℝ) :
    f (flagVertex v hP hC k) ≤ f y :=
  apply_leastVertex_le hf hy
