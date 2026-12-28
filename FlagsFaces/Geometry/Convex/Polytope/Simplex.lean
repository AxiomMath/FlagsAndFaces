module

public import Challenge.FlagsAndFaces
import FlagsFaces.Analysis.Convex.Hull
import FlagsFaces.Combinatorics.Enumerative.FinsetChain
import FlagsFaces.Geometry.Convex.Polytope.Face
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis

/-!
# The faces and flags of the standard simplex

The faces of the standard simplex in `ι → ℝ` are the sets `stdSimplexFace ℝ s` of its points whose
coordinates vanish outside a set `s` of indices, and such a face has dimension `#s - 1`. So the
complete flags are the orders of the vertices.

## Main definitions

* `stdSimplexFace`: for a set `s` of indices, the points of the standard simplex in `ι → 𝕜` whose
  coordinates vanish outside `s`. The scalars `𝕜` are a semiring with a partial order.

## Main statements

* `stdSimplexFace_eq_convexHull`: over a linearly ordered field, `stdSimplexFace 𝕜 s` is the convex
  hull of the unit vectors with index in `s`.
* `Convex.polytopeDim_stdSimplexFace`: `stdSimplexFace ℝ s` has dimension `#s - 1`.
* `Convex.isFace_stdSimplex_iff`: the faces of the standard simplex in `ι → ℝ` are the sets
  `stdSimplexFace ℝ s`.
* `Convex.isPolytope_stdSimplex`: the standard simplex is a polytope.
* `Convex.polytopeDim_stdSimplex`: the standard simplex on `n` vertices has dimension `n - 1`.
* `Convex.numFaces_stdSimplex`: the standard simplex on `n` vertices has `2 ^ n - 1` nonempty faces;
  the tetrahedron, with `n = 4`, has `15`.
* `Convex.numFlags_stdSimplex`: the standard simplex on `n` vertices has `n !` complete flags.

## Implementation notes

The standard simplex is written as the set of the points of `ι → ℝ` with nonnegative coordinates
and sum `1`. In Mathlib the standard simplex is the type `Convexity.StdSimplex`, after which the
lemmas are named, and the set is the range of its weights: see
`Convexity.StdSimplex.range_toFun_comp_weights`. Mathlib's older name `stdSimplex` for the set is
deprecated.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open Finset
open scoped Nat

variable {ι : Type*} [Fintype ι] {s t : Finset ι}

/-! ### The sets `stdSimplexFace 𝕜 s` -/

section OrderedSemiring

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]

variable (𝕜) in
/-- The points of the standard simplex in `ι → 𝕜` whose coordinates outside `s` vanish. -/
def stdSimplexFace (s : Finset ι) : Set (ι → 𝕜) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0}

/-- A point lies in `stdSimplexFace 𝕜 s` when its coordinates are nonnegative with sum `1` and
vanish outside `s`. -/
theorem mem_stdSimplexFace {x : ι → 𝕜} :
    x ∈ stdSimplexFace 𝕜 s ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0 :=
  Iff.rfl

/-- With all indices allowed, `stdSimplexFace` is the whole standard simplex. -/
theorem stdSimplexFace_univ :
    stdSimplexFace 𝕜 univ = {x : ι → 𝕜 | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  simp [stdSimplexFace]

/-- The coordinates in `s` of a point of `stdSimplexFace 𝕜 s` have sum `1`. -/
theorem sum_eq_one_of_mem_stdSimplexFace {x : ι → 𝕜} (hx : x ∈ stdSimplexFace 𝕜 s) :
    ∑ i ∈ s, x i = 1 := by
  obtain ⟨-, hsum, hzero⟩ := mem_stdSimplexFace.1 hx
  exact (sum_subset (subset_univ s) fun i _ hi ↦ hzero i hi).trans hsum

variable [Nontrivial 𝕜]

/-- With no index allowed, `stdSimplexFace` is empty. -/
@[simp]
theorem stdSimplexFace_empty : stdSimplexFace 𝕜 (∅ : Finset ι) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ by simpa using sum_eq_one_of_mem_stdSimplexFace hx

variable [ZeroLEOneClass 𝕜]

/-- The unit vectors in `stdSimplexFace 𝕜 s` are those with index in `s`. -/
@[simp]
theorem single_mem_stdSimplexFace_iff [DecidableEq ι] {i : ι} :
    (Pi.single i 1 : ι → 𝕜) ∈ stdSimplexFace 𝕜 s ↔ i ∈ s := by
  refine ⟨fun h ↦ by_contra fun hi ↦ by simpa using (mem_stdSimplexFace.1 h).2.2 i hi,
    fun hi ↦ mem_stdSimplexFace.2 ⟨fun j ↦ ?_, by simp,
      fun j hj ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm 1⟩⟩
  rw [Pi.single_apply]
  split_ifs <;> simp

/-- Inclusion of the sets `stdSimplexFace 𝕜 s` is inclusion of the index sets. -/
@[simp]
theorem stdSimplexFace_subset_iff : stdSimplexFace 𝕜 s ⊆ stdSimplexFace 𝕜 t ↔ s ⊆ t := by
  classical
  refine ⟨fun h i hi ↦ single_mem_stdSimplexFace_iff.1 (h (single_mem_stdSimplexFace_iff.2 hi)),
    fun h x hx ↦ ?_⟩
  obtain ⟨hnonneg, hsum, hzero⟩ := mem_stdSimplexFace.1 hx
  exact mem_stdSimplexFace.2 ⟨hnonneg, hsum, fun i hi ↦ hzero i fun his ↦ hi (h his)⟩

/-- Strict inclusion of the sets `stdSimplexFace 𝕜 s` is strict inclusion of the index sets. -/
@[simp]
theorem stdSimplexFace_ssubset_iff : stdSimplexFace 𝕜 s ⊂ stdSimplexFace 𝕜 t ↔ s ⊂ t := by
  simp [ssubset_iff_subset_not_subset]

/-- Different index sets give different sets `stdSimplexFace 𝕜 s`. -/
theorem stdSimplexFace_injective :
    Function.Injective (stdSimplexFace 𝕜 : Finset ι → Set (ι → 𝕜)) := fun _ _ h ↦
  (stdSimplexFace_subset_iff.1 h.subset).antisymm (stdSimplexFace_subset_iff.1 h.symm.subset)

/-- `stdSimplexFace 𝕜 s` is nonempty exactly when `s` is. -/
@[simp]
theorem stdSimplexFace_nonempty_iff : (stdSimplexFace 𝕜 s).Nonempty ↔ s.Nonempty := by
  classical
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨_, single_mem_stdSimplexFace_iff.2 hi⟩⟩
  exact nonempty_of_sum_ne_zero ((sum_eq_one_of_mem_stdSimplexFace hx).trans_ne one_ne_zero)

end OrderedSemiring

/-- `stdSimplexFace 𝕜 s` is the convex hull of the unit vectors with index in `s`. -/
theorem stdSimplexFace_eq_convexHull {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [DecidableEq ι] (s : Finset ι) :
    stdSimplexFace 𝕜 s = convexHull 𝕜 ((fun i ↦ (Pi.single i 1 : ι → 𝕜)) '' s) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_)
  · obtain ⟨hnonneg, -, hzero⟩ := mem_stdSimplexFace.1 hx
    have hsum : ∑ i ∈ s, x i • (Pi.single i 1 : ι → 𝕜) = x := by
      ext j
      by_cases hj : j ∈ s
      · simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, hj, hzero j hj]
    rw [← hsum]
    exact (convex_convexHull 𝕜 _).sum_mem (fun i _ ↦ hnonneg i)
      (sum_eq_one_of_mem_stdSimplexFace hx)
      fun i hi ↦ subset_convexHull 𝕜 _ (Set.mem_image_of_mem _ (mem_coe.2 hi))
  · rw [Set.image_subset_iff]
    exact fun i hi ↦ single_mem_stdSimplexFace_iff.2 hi
  · obtain ⟨hx0, hx1, hxs⟩ := mem_stdSimplexFace.1 hx
    obtain ⟨hy0, hy1, hys⟩ := mem_stdSimplexFace.1 hy
    refine mem_stdSimplexFace.2 ⟨fun i ↦ ?_, ?_, fun i hi ↦ by simp [hxs i hi, hys i hi]⟩
    · exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
    · simp [sum_add_distrib, ← mul_sum, hx1, hy1, hab]

namespace Convex

/-- The dimension of `stdSimplexFace ℝ s` is one less than the number of its vertices. For empty `s`
the set is empty, and both sides are `0` by convention. -/
theorem polytopeDim_stdSimplexFace (s : Finset ι) :
    polytopeDim (stdSimplexFace ℝ s) = #s - 1 := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [polytopeDim]
  rw [polytopeDim, stdSimplexFace_eq_convexHull, vectorSpan_convexHull, ← coe_image]
  have hind := (Pi.linearIndependent_single_one ι ℝ).affineIndependent
  exact hind.finrank_vectorSpan_image_finset (Nat.sub_add_cancel hs.card_pos).symm

/-! ### The faces of the standard simplex -/

/-- The points of the standard simplex at which a linear functional is greatest form one of the
sets `stdSimplexFace ℝ s`. -/
private theorem exists_stdSimplexFace_eq (l : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ s, stdSimplexFace ℝ s =
      {x | x ∈ stdSimplexFace ℝ univ ∧ ∀ y ∈ stdSimplexFace ℝ univ, l y ≤ l x} := by
  classical
  have hl {x : ι → ℝ} (hx : x ∈ stdSimplexFace ℝ univ) (c : ℝ) :
      ∑ i, x i * (c - l (Pi.single i 1)) = c - l x := by
    have hx' : l x = ∑ i, x i * l (Pi.single i 1) := by
      simpa [Pi.basisFun_apply] using (congrArg l ((Pi.basisFun ℝ ι).sum_repr x)).symm
    simp [mul_sub, ← sum_mul, sum_eq_one_of_mem_stdSimplexFace hx, hx']
  refine ⟨({i | ∀ j, l (Pi.single j 1) ≤ l (Pi.single i 1)} : Finset ι), Set.ext fun x ↦
    ⟨fun hx ↦ ?_, fun ⟨hx, hxmax⟩ ↦ ?_⟩⟩
  · have hxu : x ∈ stdSimplexFace ℝ univ := stdSimplexFace_subset_iff.2 (subset_univ _) hx
    obtain ⟨hx0, -, hxs⟩ := mem_stdSimplexFace.1 hx
    refine ⟨hxu, fun y hy ↦ sub_nonpos.1 ?_⟩
    rw [← hl hxu]
    refine sum_nonpos fun i _ ↦ ?_
    by_cases hi : ∀ j, l (Pi.single j 1) ≤ l (Pi.single i 1)
    · have hyi := (sum_nonneg fun j _ ↦ mul_nonneg ((mem_stdSimplexFace.1 hy).1 j)
        (sub_nonneg.2 (hi j))).trans_eq (hl hy _)
      exact mul_nonpos_of_nonneg_of_nonpos (hx0 i) (sub_nonpos.2 (sub_nonneg.1 hyi))
    · simp [hxs i (by simpa using hi)]
  · obtain ⟨hx0, hx1, -⟩ := mem_stdSimplexFace.1 hx
    refine mem_stdSimplexFace.2 ⟨hx0, hx1, fun i hi ↦ ?_⟩
    have hle (j : ι) : l (Pi.single j 1) ≤ l x :=
      hxmax _ (single_mem_stdSimplexFace_iff.2 (mem_univ j))
    have h0 := hl hx (l x)
    rw [sub_self, sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hx0 j) (sub_nonneg.2 (hle j))] at h0
    refine (mul_eq_zero.1 (h0 i (mem_univ i))).resolve_right fun h ↦ hi ?_
    simpa using fun j ↦ (hle j).trans_eq (sub_eq_zero.1 h)

/-- Each set `stdSimplexFace ℝ s` is a face of the standard simplex: for nonempty `s` it is the set
where the sum of the coordinates in `s` is greatest. -/
theorem isFace_stdSimplexFace (s : Finset ι) :
    IsFace {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} (stdSimplexFace ℝ s) := by
  classical
  rw [← stdSimplexFace_univ]
  obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
  · simpa using isFace_empty _
  refine isFace_iff.2 (.inr (.inr ⟨∑ i ∈ s, LinearMap.proj i, Set.ext fun x ↦ ⟨fun hx ↦ ?_,
    fun ⟨hx, hmax⟩ ↦ ?_⟩⟩))
  · refine ⟨stdSimplexFace_subset_iff.2 (subset_univ s) hx, fun y hy ↦ ?_⟩
    obtain ⟨hy0, hy1, -⟩ := mem_stdSimplexFace.1 hy
    simpa [sum_eq_one_of_mem_stdSimplexFace hx, hy1] using
      sum_le_univ_sum_of_nonneg (s := s) hy0
  · obtain ⟨hx0, hx1, -⟩ := mem_stdSimplexFace.1 hx
    refine mem_stdSimplexFace.2 ⟨hx0, hx1, fun i hi ↦ ?_⟩
    have hs : 1 ≤ ∑ i ∈ s, x i := by
      simpa [hj] using hmax _ (single_mem_stdSimplexFace_iff.2 (mem_univ j))
    have hsc : x i ≤ ∑ i ∈ sᶜ, x i := single_le_sum (fun j _ ↦ hx0 j) (mem_compl.2 hi)
    linarith [hx0 i, sum_add_sum_compl s x]

/-- The faces of the standard simplex are the sets `stdSimplexFace ℝ s`. The empty face is the one
of `s = ∅`. -/
theorem isFace_stdSimplex_iff {F : Set (ι → ℝ)} :
    IsFace {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} F ↔ ∃ s, stdSimplexFace ℝ s = F := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← stdSimplexFace_univ, isFace_iff] at h
    obtain rfl | rfl | ⟨l, rfl⟩ := h
    · exact ⟨∅, stdSimplexFace_empty⟩
    · exact ⟨univ, rfl⟩
    · exact exists_stdSimplexFace_eq l
  · rintro ⟨s, rfl⟩
    exact isFace_stdSimplexFace s

/-! ### The numbers of the standard simplex -/

/-- The standard simplex in `ι → ℝ`, for a finite nonempty type `ι`, is a polytope. -/
theorem isPolytope_stdSimplex [Nonempty ι] :
    IsPolytope {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  classical
  rw [← stdSimplexFace_univ]
  exact isPolytope_iff.2 ⟨stdSimplexFace_nonempty_iff.2 univ_nonempty,
    univ.image fun i ↦ Pi.single i 1, by rw [coe_image, stdSimplexFace_eq_convexHull]⟩

/-- The dimension of the standard simplex in `ι → ℝ` is one less than the number of its vertices.
For empty `ι` the simplex is empty, and both sides are `0` by convention. -/
theorem polytopeDim_stdSimplex :
    polytopeDim {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} = Fintype.card ι - 1 := by
  rw [← stdSimplexFace_univ, polytopeDim_stdSimplexFace, card_univ]

/-- The standard simplex in `ι → ℝ` has `2 ^ n - 1` nonempty faces, where `n` is the number of its
vertices: one for each nonempty set of vertices. For empty `ι` the simplex is empty and has none.
The tetrahedron is the case `n = 4`, with `15` nonempty faces (Bondarenko and Poliakova, proof of
Theorem 1, p. 5). -/
theorem numFaces_stdSimplex :
    numFaces {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} = 2 ^ Fintype.card ι - 1 := by
  classical
  have hfaces : {F | IsFace {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} F ∧ F.Nonempty} =
      stdSimplexFace ℝ '' (({∅}ᶜ : Finset (Finset ι)) : Set (Finset ι)) := by
    ext F
    constructor
    · rintro ⟨hF, hne⟩
      obtain ⟨s, rfl⟩ := isFace_stdSimplex_iff.1 hF
      exact ⟨s, by simpa [nonempty_iff_ne_empty] using hne, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨isFace_stdSimplexFace s, by simpa [nonempty_iff_ne_empty] using hs⟩
  rw [numFaces, hfaces, Set.ncard_image_of_injective _ stdSimplexFace_injective,
    Set.ncard_coe_finset, card_compl, Fintype.card_finset, card_singleton]

/-- The standard simplex in `ι → ℝ`, for a finite nonempty type `ι`, has `n !` complete flags, where
`n` is the number of its vertices: one for each order of the vertices. The tetrahedron is the case
`n = 4`, with `24` complete flags (Bondarenko and Poliakova, proof of Theorem 1, p. 5). -/
theorem numFlags_stdSimplex [Nonempty ι] :
    numFlags {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} = (Fintype.card ι)! := by
  have hdim : Fintype.card ι =
      polytopeDim {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} + 1 := by
    rw [polytopeDim_stdSimplex, Nat.sub_add_cancel Fintype.card_pos]
  have hflags : completeFlags {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} =
      (fun s i ↦ stdSimplexFace ℝ (s i)) ''
        {s : Fin (polytopeDim {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} + 1) → Finset ι |
          (∀ i, #(s i) = (i : ℕ) + 1) ∧ StrictMono s} := by
    rw [completeFlags]
    ext F
    constructor
    · rintro ⟨hF, hmono, -⟩
      choose s hs using fun i ↦ isFace_stdSimplex_iff.1 (hF i).1
      obtain rfl : (fun i ↦ stdSimplexFace ℝ (s i)) = F := funext hs
      refine ⟨s, ⟨fun i ↦ ?_, fun i j hij ↦ stdSimplexFace_ssubset_iff.1 (hmono hij)⟩, rfl⟩
      have hpos := card_pos.2 (stdSimplexFace_nonempty_iff.1 (hF i).2.1)
      have hi := (polytopeDim_stdSimplexFace (s i)).symm.trans (hF i).2.2
      lia
    · rintro ⟨s, ⟨hc, hs⟩, rfl⟩
      refine ⟨fun i ↦ ⟨isFace_stdSimplexFace (s i), ?_, ?_⟩,
        fun i j hij ↦ stdSimplexFace_ssubset_iff.2 (hs hij), ?_⟩
      · exact stdSimplexFace_nonempty_iff.2 (card_pos.1 (by simp [hc]))
      · simp [polytopeDim_stdSimplexFace, hc]
      · have hlast := (card_eq_iff_eq_univ (s (Fin.last _))).1 (by rw [hc, Fin.val_last, hdim])
        exact (congrArg (stdSimplexFace ℝ) hlast).trans stdSimplexFace_univ
  rw [numFlags_eq_ncard_completeFlags, hflags, Set.ncard_image_of_injective _ fun s t h ↦
      funext fun i ↦ stdSimplexFace_injective (congrFun h i),
    ncard_setOfPred_card_eq_and_strictMono hdim, ← hdim]

end Convex
