module

public import Challenge.FlagsAndFaces
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import FlagsFaces.Analysis.Convex.Hull
import FlagsFaces.LinearAlgebra.AffineSpace.VectorSpan
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Faces of a convex polytope

This file holds the basic facts on the faces of a set `P` in a real vector space, on their rank
`dim + 1`, and on the faces of a convex polytope.

## Main statements

Lemmas that open the definitions of `Challenge/FlagsAndFaces.lean`:

* `Convex.isPolytope_iff`, `Convex.IsPolytope.nonempty`: a polytope is a nonempty convex hull of
  finitely many points.
* `Convex.isFace_iff`: the three kinds of faces. `Convex.isFace_empty`, `Convex.isFace_self` and
  `Convex.isFace_setOfPred_forall_le` say of each kind that it is a face.
* `Convex.numFlags_eq_ncard_completeFlags`: `F(P)` is the number of the complete flags of `P`.

Faces of any set `P`:

* `Convex.IsFace.subset`, `Convex.IsFace.isExtreme`, `Convex.IsFace.convex`: a face of `P` is a
  subset of `P`, an extreme one, and convex if `P` is.
* `Convex.IsFace.exists_eq_setOfPred`: a nonempty face is the set where some linear functional is
  greatest.
* `Convex.isFace_iff_exists_affineMap`: the faces of `P` are the sets of the zeros in `P` of the
  affine functions that are nonnegative on `P`.
* `Convex.IsFace.mono`: a face of `P` is a face of each subset of `P` that contains it.
* `Convex.IsFace.isFace_iff_subset`: a face of `P` is a face of a subset `G` of `P`, such as another
  face, if and only if it is contained in `G`.
* `Convex.IsFace.inter`: the intersection of two faces is a face. So the faces of `P` form a
  meet-semilattice, `Convex.Face.instSemilatticeInf`.
* `Convex.isFace_image_iff`, `Convex.numFaces_image`: an injective affine map carries the faces of
  `P` to the faces of its image, and keeps the number of the nonempty ones.
* `IsExtreme.eq_convexHull_inter`, `Convex.IsFace.eq_convexHull_inter`: a convex extreme subset of
  the convex hull of `s`, such as a face, is the convex hull of the points of `s` that lie in it.

The order and the rank of the faces:

* `Convex.Face.coe_bot`, `Convex.Face.coe_top`, `Convex.Face.coe_inf`,
  `Convex.Face.nonempty_iff_ne_bot`: the least face is `∅`, the greatest is `P`, the meet of two
  faces is their intersection, and every face but the least is nonempty.
* `Convex.numFaces_eq_ncard_ne_bot`: `N(P)` is the number of the faces other than the least.
* `Convex.faceRank_congr`: the rank of a face depends only on the face as a set.
* `Convex.faceRank_bot`, `Convex.faceRank_of_nonempty`, `Convex.faceRank_top`,
  `Convex.faceRank_eq_zero`: the rank of the empty face is `0`, that of a nonempty face `F` is
  `dim F + 1`, that of `P` is `dim P + 1`, and only the empty face has rank `0`.
* `Convex.polytopeDim_eq_zero_iff`: a set whose affine hull has finite dimension has dimension `0`
  if and only if it has at most one point.
* `IsExtreme.exists_eq_singleton_of_polytopeDim_eq_zero`: a nonempty extreme subset of `P`, such as
  a face, that has dimension `0` and whose affine hull has finite dimension is `{x}` for an extreme
  point `x` of `P`.
* `Convex.polytopeDim_image`: an injective affine map keeps the dimension.
* `Convex.IsFace.vectorSpan_lt`, `Convex.IsFace.polytopeDim_lt`: the direction of the affine hull
  grows strictly from a nonempty face of `P` to a larger subset of `P`, and so does the dimension if
  the affine hull of the larger set has finite dimension.

Polytopes:

* `Convex.IsPolytope.convex`, `Convex.IsPolytope.finite_extremePoints`: a polytope is convex and has
  finitely many extreme points.
* `Convex.IsPolytope.exists_finset_neg_mem_eq_convexHull`: a polytope `P = -P` is the convex hull of
  a finite nonempty set `S = -S`.
* `Convex.IsPolytope.exists_isMaxOn`: a linear functional has a greatest value on a polytope.
* `Convex.IsPolytope.finiteDimensional_vectorSpan_of_subset`: the affine hull of a subset of a
  polytope has finite dimension.
* `Convex.IsPolytope.of_isFace`: a nonempty face of a polytope is a polytope.
* `Convex.IsPolytope.finite_setOfPred_isFace`: a polytope has finitely many faces.
* `Convex.IsFace.trans`: a face of a face of a polytope is a face of the polytope.
* `Convex.IsPolytope.isFace_iff_isFace_and_subset`: the faces of a face `G` of a polytope `P` are
  the faces of `P` that lie in `G`.
* `Convex.IsPolytope.strictMono_faceRank`: the rank `dim + 1` of a face is strictly monotone.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

/-- A convex extreme subset of the convex hull of `s` is the convex hull of the points of `s` that
lie in it. -/
theorem IsExtreme.eq_convexHull_inter {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {s F : Set E}
    (hF : IsExtreme 𝕜 (convexHull 𝕜 s) F) (hconv : Convex 𝕜 F) : F = convexHull 𝕜 (s ∩ F) := by
  -- The points of the hull that lie in the hull of `s ∩ F` if they lie in `F`.
  have hconv' : Convex 𝕜 {y | y ∈ convexHull 𝕜 s ∧ (y ∈ F → y ∈ convexHull 𝕜 (s ∩ F))} := by
    refine convex_iff_forall_pos.2 fun y hy z hz a b ha hb hab ↦
      ⟨convex_convexHull 𝕜 s hy.1 hz.1 ha.le hb.le hab, fun h ↦ ?_⟩
    have hseg : a • y + b • z ∈ openSegment 𝕜 y z := ⟨a, b, ha, hb, hab, rfl⟩
    exact convex_convexHull 𝕜 _ (hy.2 (hF.left_mem_of_mem_openSegment hy.1 hz.1 h hseg))
      (hz.2 (hF.right_mem_of_mem_openSegment hy.1 hz.1 h hseg)) ha.le hb.le hab
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min Set.inter_subset_right hconv)
  refine (convexHull_min (fun y hy ↦ ?_) hconv' (hF.subset hx)).2 hx
  exact ⟨subset_convexHull 𝕜 s hy, fun hyF ↦ subset_convexHull 𝕜 _ ⟨hy, hyF⟩⟩

namespace Convex

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {P F G : Set V}

/-! ### Opening the definitions -/

/-- A polytope is a nonempty set that is the convex hull of finitely many points. -/
theorem isPolytope_iff :
    IsPolytope P ↔ P.Nonempty ∧ ∃ S : Finset V, P = convexHull ℝ (S : Set V) := Iff.rfl

/-- A polytope is nonempty. -/
protected theorem IsPolytope.nonempty (hP : IsPolytope P) : P.Nonempty :=
  (isPolytope_iff.1 hP).1

/-- A face of `P` is the empty set, `P` itself, or the set of the points of `P` at which some linear
functional is greatest. -/
theorem isFace_iff :
    IsFace P F ↔ F = ∅ ∨ F = P ∨ ∃ l : V →ₗ[ℝ] ℝ, F = {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} := Iff.rfl

/-- The empty set is a face of every set. -/
theorem isFace_empty (P : Set V) : IsFace P ∅ :=
  isFace_iff.2 (.inl rfl)

/-- Every set is a face of itself. -/
theorem isFace_self (P : Set V) : IsFace P P :=
  isFace_iff.2 (.inr (.inl rfl))

/-- The set of the points of `P` at which a linear functional is greatest is a face of `P`. -/
theorem isFace_setOfPred_forall_le (P : Set V) (l : V →ₗ[ℝ] ℝ) :
    IsFace P {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} :=
  isFace_iff.2 (.inr (.inr ⟨l, rfl⟩))

/-- `F(P)` is the number of elements of the set of the complete flags of `P`. -/
theorem numFlags_eq_ncard_completeFlags (P : Set V) : numFlags P = (completeFlags P).ncard := rfl

/-! ### Faces of a set -/

/-- A face of `P` is a subset of `P`. -/
protected theorem IsFace.subset (hF : IsFace P F) : F ⊆ P := by
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact Set.empty_subset P
  · exact Set.Subset.rfl
  · exact Set.sep_subset _ _

/-- A nonempty face is the set where some linear functional is greatest; for `P` itself the
functional is `0`. -/
theorem IsFace.exists_eq_setOfPred (hF : IsFace P F) (hne : F.Nonempty) :
    ∃ l : V →ₗ[ℝ] ℝ, F = {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} := by
  obtain rfl | rfl | hl := hF
  · simp at hne
  · exact ⟨0, by simp⟩
  · exact hl

/-- The faces of `P` are the sets of the zeros in `P` of the affine functions that are nonnegative
on `P`. -/
theorem isFace_iff_exists_affineMap :
    IsFace P F ↔ ∃ g : V →ᵃ[ℝ] ℝ, (∀ p ∈ P, 0 ≤ g p) ∧ F = {p ∈ P | g p = 0} := by
  constructor
  · intro hF
    obtain rfl | ⟨z, hz⟩ := F.eq_empty_or_nonempty
    · exact ⟨.const ℝ V 1, by simp, by simp⟩
    obtain ⟨l, rfl⟩ := hF.exists_eq_setOfPred ⟨z, hz⟩
    refine ⟨.const ℝ V (l z) - l.toAffineMap, fun p hp ↦ by simpa using hz.2 p hp,
      Set.ext fun p ↦ and_congr_right fun hp ↦ ?_⟩
    simp only [AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
      sub_eq_zero]
    exact ⟨fun h ↦ (h z hz.1).antisymm (hz.2 p hp), fun h ↦ h ▸ hz.2⟩
  · rintro ⟨g, hg, rfl⟩
    obtain h | ⟨z, hz, hz0⟩ := {p ∈ P | g p = 0}.eq_empty_or_nonempty
    · exact h ▸ isFace_empty P
    have key (p q : V) : (-g.linear) q ≤ (-g.linear) p ↔ g p ≤ g q := by
      rw [congrFun g.decomp p, congrFun g.decomp q]
      simp
    convert isFace_setOfPred_forall_le P (-g.linear) using 1
    refine Set.ext fun p ↦ and_congr_right fun hp ↦ ?_
    simp only [key]
    exact ⟨fun h q hq ↦ h ▸ hg q hq, fun h ↦ (hz0 ▸ h z hz).antisymm (hg p hp)⟩

/-- A face of `P` is an extreme subset of `P`. -/
protected theorem IsFace.isExtreme (hF : IsFace P F) : IsExtreme ℝ P F := by
  refine ⟨hF.subset, fun x hx y hy z hz hzxy ↦ ?_⟩
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact absurd hz (Set.notMem_empty z)
  · exact hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzxy
  refine ⟨hx, fun w hw ↦ (hz.2 w hw).trans ?_⟩
  have hzy := hz.2 y hy
  simp only [map_add, map_smul, smul_eq_mul] at hzy ⊢
  obtain rfl := eq_sub_of_add_eq hab
  have hyx : l y ≤ l x := le_of_mul_le_mul_left (by linarith) ha
  linarith [mul_le_mul_of_nonneg_left hyx hb.le]

/-- A face of a convex set is convex. -/
protected theorem IsFace.convex (hF : IsFace P F) (hP : Convex ℝ P) : Convex ℝ F := by
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact convex_empty
  · exact hP
  · exact fun x hx y hy a b ha hb hab ↦ ⟨hP hx.1 hy.1 ha hb hab, fun z hz ↦
      convex_halfSpace_ge l.isLinear (l z) (hx.2 z hz) (hy.2 z hz) ha hb hab⟩

/-- A face of `P` is a face of each subset of `P` that contains it. -/
protected theorem IsFace.mono (hF : IsFace P F) (hGP : G ⊆ P) (hFG : F ⊆ G) : IsFace G F := by
  obtain rfl | ⟨z, hz⟩ := F.eq_empty_or_nonempty
  · exact .inl rfl
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact .inl rfl
  · exact .inr (.inl (hFG.antisymm hGP))
  · exact .inr (.inr ⟨l, Set.ext fun x ↦ ⟨fun hx ↦ ⟨hFG hx, fun y hy ↦ hx.2 y (hGP hy)⟩,
      fun hx ↦ ⟨hGP hx.1, fun y hy ↦ (hz.2 y hy).trans (hx.2 z (hFG hz))⟩⟩⟩)

/-- A face of `P` is a face of a subset `G` of `P`, such as another face, if and only if it is
contained in `G`. -/
theorem IsFace.isFace_iff_subset (hF : IsFace P F) (hG : G ⊆ P) : IsFace G F ↔ F ⊆ G :=
  ⟨IsFace.subset, hF.mono hG⟩

/-- Bondarenko and Poliakova, proof of Proposition A, p. 3: the intersection of two faces is again a
face. The source takes the faces of a polytope; any set `P` will do. -/
protected theorem IsFace.inter (hF : IsFace P F) (hG : IsFace P G) : IsFace P (F ∩ G) := by
  obtain h | ⟨z, hzF, hzG⟩ := (F ∩ G).eq_empty_or_nonempty
  · exact .inl h
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact absurd hzF (Set.notMem_empty z)
  · rwa [Set.inter_eq_right.2 hG.subset]
  obtain rfl | rfl | ⟨l', rfl⟩ := hG
  · exact absurd hzG (Set.notMem_empty z)
  · rw [Set.inter_eq_left.2 (Set.sep_subset _ _)]
    exact .inr (.inr ⟨l, rfl⟩)
  refine .inr (.inr ⟨l + l', Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩)
  · exact ⟨hx.1.1, fun y hy ↦ add_le_add (hx.1.2 y hy) (hx.2.2 y hy)⟩
  · have hzx := hx.2 z hzF.1
    rw [LinearMap.add_apply, LinearMap.add_apply] at hzx
    have hl := hzF.2 x hx.1
    have hl' := hzG.2 x hx.1
    exact ⟨⟨hx.1, fun y hy ↦ by linarith [hzF.2 y hy]⟩, hx.1, fun y hy ↦ by linarith [hzG.2 y hy]⟩

/-- An injective affine map carries the faces of `P` to faces of the image of `P`. -/
protected theorem IsFace.image (hF : IsFace P F) {f : V →ᵃ[ℝ] W} (hf : Function.Injective f) :
    IsFace (f '' P) (f '' F) := by
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact .inl (Set.image_empty f)
  · exact .inr (.inl rfl)
  obtain ⟨g, hg⟩ := f.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (f.linear_injective_iff.2 hf))
  -- On the image of `f`, the functional `l ∘ g` is `l` up to a constant.
  have key (x : V) : l (g (f x)) = l x + l (g (f 0)) := by
    rw [congrFun f.decomp x, Pi.add_apply, map_add, map_add, ← LinearMap.comp_apply g, hg,
      LinearMap.id_apply]
  refine .inr (.inr ⟨l ∘ₗ g, Set.ext fun z ↦ ⟨?_, ?_⟩⟩)
  · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
    refine ⟨Set.mem_image_of_mem f hx, Set.forall_mem_image.2 fun y hy ↦ ?_⟩
    simpa [key x, key y] using hmax y hy
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    refine Set.mem_image_of_mem f ⟨hx, fun y hy ↦ ?_⟩
    simpa [key x, key y] using hmax (f y) (Set.mem_image_of_mem f hy)

/-- Under an injective affine map the image of `F` is a face of the image of `P` if and only if `F`
is a face of `P`. -/
theorem isFace_image_iff {f : V →ᵃ[ℝ] W} (hf : Function.Injective f) :
    IsFace (f '' P) (f '' F) ↔ IsFace P F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image hf⟩
  obtain h | h | ⟨m, h⟩ := h
  · exact .inl (Set.image_eq_empty.1 h)
  · exact .inr (.inl (hf.image_injective h))
  refine .inr (.inr ⟨m ∘ₗ f.linear, Set.ext fun x ↦ ?_⟩)
  have hlin (y : V) : f.linear y = f y - f 0 := eq_sub_of_add_eq (congrFun f.decomp y).symm
  rw [← hf.mem_set_image, h]
  simp [hf.eq_iff, hlin]

/-- An injective affine map keeps the number of the nonempty faces. -/
theorem numFaces_image {f : V →ᵃ[ℝ] W} (hf : Function.Injective f) :
    numFaces (f '' P) = numFaces P := by
  rw [numFaces, numFaces, ← Set.ncard_image_of_injective _ hf.image_injective]
  congr 1
  ext G
  constructor
  · rintro ⟨hG, hne⟩
    obtain ⟨F, -, rfl⟩ := Set.subset_image_iff.1 hG.subset
    exact ⟨F, ⟨(isFace_image_iff hf).1 hG, Set.image_nonempty.1 hne⟩, rfl⟩
  · rintro ⟨F, ⟨hF, hne⟩, rfl⟩
    exact ⟨hF.image hf, hne.image f⟩

/-- A face of the convex hull of `s` is the convex hull of the points of `s` that lie in it. -/
theorem IsFace.eq_convexHull_inter {s : Set V} (hF : IsFace (convexHull ℝ s) F) :
    F = convexHull ℝ (s ∩ F) :=
  hF.isExtreme.eq_convexHull_inter (hF.convex (convex_convexHull ℝ s))

/-! ### The order and the rank of the faces -/

/-- The faces of `P`, ordered by inclusion, form a meet-semilattice: the meet of two faces is their
intersection. -/
instance Face.instSemilatticeInf : SemilatticeInf (Face P) :=
  Subtype.semilatticeInf fun _ _ ↦ IsFace.inter

/-- The meet of two faces is their intersection. -/
@[simp]
theorem Face.coe_inf (X Y : Face P) : ((X ⊓ Y : Face P) : Set V) = (X : Set V) ∩ Y :=
  Subtype.coe_inf (fun _ _ ↦ IsFace.inter) X Y

/-- The least face of `P` is the empty set. -/
@[simp]
theorem Face.coe_bot : ((⊥ : Face P) : Set V) = ∅ :=
  (Subtype.coe_bot (.inl Set.bot_eq_empty)).trans Set.bot_eq_empty

/-- The greatest face of `P` is `P`. -/
@[simp]
theorem Face.coe_top : ((⊤ : Face P) : Set V) = P :=
  (⊤ : Face P).2.subset.antisymm (le_top (a := (⟨P, .inr (.inl rfl)⟩ : Face P)))

/-- A face is nonempty as a set if and only if it is not the least face. -/
theorem Face.nonempty_iff_ne_bot {F : Face P} : (F : Set V).Nonempty ↔ F ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, ← Face.coe_bot (P := P), Ne, Subtype.coe_inj]

/-- `N(P)` is the number of the faces of `P` other than the least one. -/
theorem numFaces_eq_ncard_ne_bot (P : Set V) : numFaces P = {F : Face P | F ≠ ⊥}.ncard := by
  rw [numFaces, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext F
  simp [← Face.nonempty_iff_ne_bot, and_comm]

/-- The rank of a face depends only on the face as a set, and not on the set `P` that it is a face
of. -/
theorem faceRank_congr {X : Face P} {Y : Face G} (h : (X : Set V) = Y) :
    faceRank X = faceRank Y := by
  simp [faceRank, h]

/-- The empty face has rank `0`. -/
@[simp]
theorem faceRank_bot : faceRank (⊥ : Face P) = 0 := by
  simp [faceRank]

/-- A nonempty face `F` has rank `dim F + 1`. -/
theorem faceRank_of_nonempty {F : Face P} (hF : (F : Set V).Nonempty) :
    faceRank F = polytopeDim (F : Set V) + 1 := by
  simp [faceRank, hF.ne_empty]

/-- A nonempty set `P` has rank `dim P + 1` as a face of itself. -/
theorem faceRank_top (hP : P.Nonempty) : faceRank (⊤ : Face P) = polytopeDim P + 1 := by
  rw [faceRank_of_nonempty (by rwa [Face.coe_top]), Face.coe_top]

/-- The least face is the only face of rank `0`. -/
@[simp]
theorem faceRank_eq_zero {F : Face P} : faceRank F = 0 ↔ F = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ faceRank_bot⟩
  by_contra hF
  simp [faceRank_of_nonempty (Face.nonempty_iff_ne_bot.2 hF)] at h

/-- A set whose affine hull has finite dimension has dimension `0` if and only if it has at most one
point. -/
theorem polytopeDim_eq_zero_iff [FiniteDimensional ℝ (vectorSpan ℝ F)] :
    polytopeDim F = 0 ↔ F.Subsingleton := by
  rw [polytopeDim, Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton]

/-- A nonempty extreme subset of `P`, such as a face, that has dimension `0` and whose affine hull
has finite dimension is `{x}` for an extreme point `x` of `P`. -/
theorem _root_.IsExtreme.exists_eq_singleton_of_polytopeDim_eq_zero
    [FiniteDimensional ℝ (vectorSpan ℝ F)] (hF : IsExtreme ℝ P F) (hne : F.Nonempty)
    (hdim : polytopeDim F = 0) : ∃ x ∈ P.extremePoints ℝ, F = {x} := by
  obtain ⟨x, hx⟩ := hne
  have hFx := (polytopeDim_eq_zero_iff.1 hdim).eq_singleton_of_mem hx
  exact ⟨x, isExtreme_singleton.1 (hFx ▸ hF), hFx⟩

/-- An injective affine map keeps the dimension of the affine hull of a set. -/
theorem polytopeDim_image {f : V →ᵃ[ℝ] W} (hf : Function.Injective f) (X : Set V) :
    polytopeDim (f '' X) = polytopeDim X := by
  rw [polytopeDim, polytopeDim, ← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective _ (f.linear_injective_iff.2 hf) _).finrank_eq.symm

/-- The direction of the affine hull grows strictly from a nonempty face of `P` to a larger subset
of `P`. -/
theorem IsFace.vectorSpan_lt (hF : IsFace P F) (hne : F.Nonempty) (hFG : F ⊂ G) (hG : G ⊆ P) :
    vectorSpan ℝ F < vectorSpan ℝ G := by
  obtain ⟨g, hg, hgF⟩ := Set.exists_of_ssubset hFG
  obtain ⟨f, hf⟩ := hne
  refine IsConcreteLE.lt_iff_le_and_exists.2 ⟨vectorSpan_mono ℝ hFG.subset, g -ᵥ f,
    vsub_mem_vectorSpan ℝ hg (hFG.subset hf), fun hmem ↦ hgF ?_⟩
  obtain rfl | rfl | ⟨l, rfl⟩ := hF
  · exact absurd hf (Set.notMem_empty f)
  · exact hG hg
  have hker : vectorSpan ℝ {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} ≤ l.ker :=
    LinearMap.vectorSpan_le_ker_iff.2 fun a ha b hb ↦ (hb.2 a ha.1).antisymm (ha.2 b hb.1)
  have hgf : l g = l f := by simpa [sub_eq_zero] using hker hmem
  exact ⟨hG hg, fun y hy ↦ (hf.2 y hy).trans hgf.ge⟩

/-- The dimension grows strictly from a nonempty face of `P` to a larger subset `G` of `P`, such as
a larger face, if the affine hull of `G` has finite dimension. -/
theorem IsFace.polytopeDim_lt [FiniteDimensional ℝ (vectorSpan ℝ G)] (hF : IsFace P F)
    (hne : F.Nonempty) (hFG : F ⊂ G) (hG : G ⊆ P) : polytopeDim F < polytopeDim G := by
  rw [polytopeDim, polytopeDim]
  exact Submodule.finrank_lt_finrank_of_lt (hF.vectorSpan_lt hne hFG hG)

/-! ### Polytopes -/

/-- A polytope is convex. -/
protected theorem IsPolytope.convex (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨-, S, rfl⟩ := hP
  exact convex_convexHull ℝ _

/-- A polytope has finitely many extreme points. -/
theorem IsPolytope.finite_extremePoints (hP : IsPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨-, S, rfl⟩ := hP
  exact S.finite_toSet.subset extremePoints_convexHull_subset

/-- A polytope that is symmetric about the origin is the convex hull of a finite nonempty set that
is symmetric about the origin. -/
theorem IsPolytope.exists_finset_neg_mem_eq_convexHull (hP : IsPolytope P)
    (hneg : ∀ x ∈ P, -x ∈ P) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ s ∈ S, -s ∈ S) ∧ P = convexHull ℝ (S : Set V) := by
  classical
  obtain ⟨hne, S, rfl⟩ := hP
  have hS : (S : Set V) ⊆ convexHull ℝ S := subset_convexHull ℝ _
  refine ⟨S ∪ S.image Neg.neg, .inl (by simpa using hne), fun s hs ↦ ?_,
    (convexHull_mono (by simp)).antisymm
      (convexHull_min (fun x hx ↦ ?_) (convex_convexHull ℝ _))⟩
  · simpa [or_comm, neg_eq_iff_eq_neg] using hs
  · obtain h | h : x ∈ S ∨ -x ∈ S := by simpa [neg_eq_iff_eq_neg] using hx
    · exact hS h
    · simpa using hneg (-x) (hS h)

/-- A linear functional has a greatest value on a polytope. -/
theorem IsPolytope.exists_isMaxOn (hP : IsPolytope P) (l : V →ₗ[ℝ] ℝ) :
    ∃ x ∈ P, IsMaxOn l P x := by
  obtain ⟨hne, S, rfl⟩ := hP
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image l (by simpa using hne)
  refine ⟨s, subset_convexHull ℝ _ hs, isMaxOn_iff.2 fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ :=
    (l.convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hy
  exact hyz.trans (hmax z hz)

/-- The affine hull of a subset of a polytope, such as a face, has finite dimension. -/
theorem IsPolytope.finiteDimensional_vectorSpan_of_subset (hP : IsPolytope P) (hF : F ⊆ P) :
    FiniteDimensional ℝ (vectorSpan ℝ F) := by
  obtain ⟨-, S, rfl⟩ := hP
  have hS := finiteDimensional_vectorSpan_of_finite ℝ S.finite_toSet
  exact Submodule.finiteDimensional_of_le
    ((vectorSpan_mono ℝ hF).trans_eq (vectorSpan_convexHull (S : Set V)))

/-- A nonempty face of a polytope is a polytope. -/
theorem IsPolytope.of_isFace (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) :
    IsPolytope F := by
  obtain ⟨-, S, rfl⟩ := hP
  refine ⟨hne, (S.finite_toSet.inter_of_left F).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact hF.eq_convexHull_inter

/-- Bondarenko and Poliakova, abstract, p. 1: the faces of a convex polytope can be counted, since
they are finitely many. -/
theorem IsPolytope.finite_setOfPred_isFace (hP : IsPolytope P) :
    {F : Set V | IsFace P F}.Finite := by
  obtain ⟨-, S, rfl⟩ := hP
  exact (S.finite_toSet.finite_subsets.image (convexHull ℝ)).subset fun F hF ↦
    ⟨S ∩ F, Set.inter_subset_left, hF.eq_convexHull_inter.symm⟩

/-- If `l` is at most `c` on the finite set `S`, and `l'` is at most `c'` at the points of `S` where
`l` is `c`, then `t * l + l'` is at most `t * c + c'` on `S` for some `t`. -/
private theorem exists_forall_mul_add_le {ι : Type*} (S : Finset ι) (l l' : ι → ℝ) {c c' : ℝ}
    (hl : ∀ s ∈ S, l s ≤ c) (hl' : ∀ s ∈ S, l s = c → l' s ≤ c') :
    ∃ t : ℝ, ∀ s ∈ S, t * l s + l' s ≤ t * c + c' := by
  have hev : ∀ᶠ t : ℝ in Filter.atTop, ∀ s ∈ S, t * l s + l' s ≤ t * c + c' := by
    refine (Filter.eventually_all_finset S).2 fun s hs ↦ ?_
    obtain h | h := (hl s hs).lt_or_eq
    · filter_upwards [(Filter.tendsto_id.atTop_mul_const (sub_pos.2 h)).eventually_ge_atTop
        (l' s - c')] with t ht
      rw [id, mul_sub] at ht
      linarith
    · exact .of_forall fun t ↦ by rw [h]; gcongr; exact hl' s hs h
  exact hev.exists

/-- Bondarenko and Poliakova, Section 2, p. 3: a face of a face `G` of a polytope `P` is a face of
`P`. With `Convex.IsFace.isFace_iff_subset`, the faces of `G` are the faces of `P` that lie in
`G`. -/
protected theorem IsFace.trans (hG : IsFace P G) (hF : IsFace G F) (hP : IsPolytope P) :
    IsFace P F := by
  obtain rfl | ⟨z, hz⟩ := F.eq_empty_or_nonempty
  · exact .inl rfl
  obtain rfl | rfl | ⟨l, rfl⟩ := hG
  · exact absurd (hF.subset hz) (Set.notMem_empty z)
  · exact hF
  obtain rfl | rfl | ⟨l', rfl⟩ := hF
  · exact absurd hz (Set.notMem_empty z)
  · exact .inr (.inr ⟨l, rfl⟩)
  obtain ⟨-, S, rfl⟩ := hP
  obtain ⟨⟨hzP, hzl⟩, hzl'⟩ := hz
  obtain ⟨t, ht⟩ := exists_forall_mul_add_le S l l'
    (fun s hs ↦ hzl s (subset_convexHull ℝ _ hs)) fun s hs h ↦
      hzl' s ⟨subset_convexHull ℝ _ hs, fun y hy ↦ (hzl y hy).trans h.ge⟩
  have hmax : ∀ y ∈ convexHull ℝ (S : Set V), t * l y + l' y ≤ t * l z + l' z := fun y hy ↦
    convexHull_min ht (convex_halfSpace_le (t • l + l').isLinear (t * l z + l' z)) hy
  -- With the factor `t + 1` in place of `t`, a point of greatest value is also greatest for `l`.
  refine .inr (.inr ⟨(t + 1) • l + l', Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩)
  · refine ⟨hx.1.1, fun y hy ↦ ?_⟩
    have hxz : l x = l z := le_antisymm (hzl x hx.1.1) (hx.1.2 z hzP)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxz]
    linarith [hmax y hy, hzl y hy, hx.2 z ⟨hzP, hzl⟩]
  · have hzx := hx.2 z hzP
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzx
    have hxz : l x = l z := le_antisymm (hzl x hx.1) (by linarith [hmax x hx.1])
    rw [hxz] at hzx
    exact ⟨⟨hx.1, fun y hy ↦ (hzl y hy).trans hxz.ge⟩, fun y hy ↦ by linarith [hzl' y hy]⟩

/-- Bondarenko and Poliakova, Section 2, p. 3: the faces of a face `G` of a polytope `P` are the
faces of `P` that lie in `G`. -/
theorem IsPolytope.isFace_iff_isFace_and_subset (hP : IsPolytope P) (hG : IsFace P G) :
    IsFace G F ↔ IsFace P F ∧ F ⊆ G :=
  ⟨fun hF ↦ ⟨hG.trans hF hP, hF.subset⟩, fun ⟨hF, hFG⟩ ↦ (hF.isFace_iff_subset hG.subset).2 hFG⟩

/-- Bondarenko and Poliakova, Section 2, p. 3: the rank `rk X = dim X + 1`, with `rk ∅ = 0`, grows
strictly along a strict chain of faces of a polytope. -/
theorem IsPolytope.strictMono_faceRank (hP : IsPolytope P) :
    StrictMono (faceRank : Face P → ℕ) := by
  intro F G hFG
  have hsub : F.1 ⊂ G.1 := Subtype.coe_lt_coe.2 hFG
  rw [faceRank_of_nonempty (Set.nonempty_of_ssubset' hsub)]
  obtain rfl | hF := eq_or_ne F ⊥
  · simp
  have hne := Face.nonempty_iff_ne_bot.2 hF
  have hfin := hP.finiteDimensional_vectorSpan_of_subset G.2.subset
  rw [faceRank_of_nonempty hne]
  exact Nat.add_lt_add_right (F.2.polytopeDim_lt hne hsub G.2.subset) 1

end Convex
