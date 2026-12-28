module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Geometry.Convex.Polytope.FaceFigure
public import FlagsFaces.Order.FaceLattice.Basic
public import Mathlib.Analysis.Convex.Extreme
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Order.Cover
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.SuccPred.Nat

/-!
# The face lattice of a convex polytope

This file shows that the faces of a polytope form a finite thin lattice in the sense of
`Order.IsThinLattice`. An interval `[F, G]` of faces is, up to a shift of the rank, the set of all
faces of another polytope, the face figure of `G` at `F`. So it is enough to know the polytopes of
rank `1`, which are points, and those of rank `2`, which are segments.

## Main definitions

* `Convex.maxFace P l`: the face of `P` on which the linear functional `l` is greatest.
* `Convex.faceFigureOrderIsoIcc`: the order isomorphism from an interval `[F, G]` of faces of a
  polytope to the faces of the face figure of `G` at `F`.

## Main statements

* `Convex.exists_eq_maxFace`: every face but the least is a `Convex.maxFace`.
* `Convex.faceRank_faceFigureOrderIsoIcc_add`: the isomorphism lowers each rank by the rank of `F`.
* `Convex.IsPolytope.finite_face`: a polytope has finitely many faces.
* `Convex.IsPolytope.isThinLattice_faceRank`: the faces of a polytope, the empty face included, form
  a lattice, graded by `dim + 1`, with the diamond property.
* `Convex.IsPolytope.nonempty_inter_extremePoints`: a nonempty face of a polytope contains a vertex.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Convex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}

/-! ### The face where a linear functional is greatest -/

/-- The face of `P` on which the linear functional `l` is greatest. It is the empty face if `l` has
no greatest value on `P`. -/
def maxFace (P : Set V) (l : V →ₗ[ℝ] ℝ) : Face P :=
  ⟨{x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x}, isFace_setOfPred_forall_le P l⟩

/-- The points of `maxFace P l` are the points of `P` where `l` is greatest. -/
@[simp]
theorem mem_maxFace {l : V →ₗ[ℝ] ℝ} {x : V} :
    x ∈ (maxFace P l : Set V) ↔ x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := Iff.rfl

/-- Every face but the least is the face where some linear functional is greatest. -/
theorem exists_eq_maxFace {X : Face P} (hX : X ≠ ⊥) : ∃ l : V →ₗ[ℝ] ℝ, X = maxFace P l := by
  obtain ⟨l, hl⟩ := X.2.exists_eq_setOfPred (Face.nonempty_iff_ne_bot.2 hX)
  exact ⟨l, Subtype.ext hl⟩

/-- A linear functional is greatest on all of `P` if and only if it is constant on `P`. -/
theorem maxFace_eq_top_iff {l : V →ₗ[ℝ] ℝ} :
    maxFace P l = ⊤ ↔ ∀ x ∈ P, ∀ y ∈ P, l x = l y := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ Subtype.ext (Set.ext fun x ↦ ?_)⟩
  · have hmem {z : V} (hz : z ∈ P) : ∀ w ∈ P, l w ≤ l z :=
      (mem_maxFace.1 (by rwa [h, Face.coe_top])).2
    exact (hmem hy x hx).antisymm (hmem hx y hy)
  · rw [mem_maxFace, Face.coe_top]
    exact and_iff_left_of_imp fun hx y hy ↦ (h y hy x hx).le

/-- On a polytope the face where a linear functional is greatest is not empty. -/
theorem IsPolytope.maxFace_ne_bot (hP : IsPolytope P) (l : V →ₗ[ℝ] ℝ) : maxFace P l ≠ ⊥ := by
  obtain ⟨x, hx, hmax⟩ := hP.exists_isMaxOn l
  exact Face.nonempty_iff_ne_bot.1 ⟨x, mem_maxFace.2 ⟨hx, isMaxOn_iff.1 hmax⟩⟩

/-! ### Intervals of faces -/

section Interval

variable {F G : Face P} {g : V →ᵃ[ℝ] ℝ}

/-- The interval `[F, G]` of faces of a polytope `P` corresponds, as an ordered set, to the faces of
the face figure of `G` at `F`. Here `g` is an affine function that is nonnegative on `G` and
vanishes on `G` exactly at the points of `F`; for `F ≤ G` there is one, by
`Convex.isFace_iff_exists_affineMap`. -/
noncomputable def faceFigureOrderIsoIcc (hP : IsPolytope P) (hg : ∀ p ∈ (G : Set V), 0 ≤ g p)
    (hF : (F : Set V) = {p ∈ (G : Set V) | g p = 0}) :
    Set.Icc F G ≃o Face (faceFigure (G : Set V) F g) :=
  let F' : Face (G : Set V) := ⟨F, isFace_iff_exists_affineMap.2 ⟨g, hg, hF⟩⟩
  let e : Set.Icc F G ≃o Set.Ici F' :=
    { toFun X := ⟨⟨X.1, X.1.2.mono G.2.subset X.2.2⟩, X.2.1⟩
      invFun X := ⟨⟨X.1, G.2.trans X.1.2 hP⟩, X.2, X.1.2.subset⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  e.trans (faceFigureOrderIso F' hg hF)

variable (hP : IsPolytope P) (hg : ∀ p ∈ (G : Set V), 0 ≤ g p)
  (hF : (F : Set V) = {p ∈ (G : Set V) | g p = 0})

/-- The isomorphism `Convex.faceFigureOrderIsoIcc` carries a face `X` to the face figure of `X`. -/
@[simp]
theorem coe_faceFigureOrderIsoIcc_apply (X : Set.Icc F G) :
    (faceFigureOrderIsoIcc hP hg hF X : Set _) = faceFigure (X : Face P) F g :=
  coe_faceFigureOrderIso_apply hg _ _

/-- The isomorphism `Convex.faceFigureOrderIsoIcc` lowers each rank by the rank of `F`. -/
theorem faceRank_faceFigureOrderIsoIcc_add (X : Set.Icc F G) :
    faceRank (faceFigureOrderIsoIcc hP hg hF X) + faceRank F = faceRank (X : Face P) := by
  let F' : Face (G : Set V) := ⟨F, isFace_iff_exists_affineMap.2 ⟨g, hg, hF⟩⟩
  let X' : Set.Ici F' := ⟨⟨X.1, X.1.2.mono G.2.subset X.2.2⟩, X.2.1⟩
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ ((X' : Face (G : Set V)) : Set V)) :=
    hP.finiteDimensional_vectorSpan_of_subset X.1.2.subset
  have h := faceRank_faceFigureOrderIso_add (F := F') hg hF X'
  rwa [faceRank_congr (X := F') (Y := F) rfl, faceRank_congr (X := X'.1) (Y := X.1) rfl] at h

include hP hg hF

/-- The rank of the face figure of `G` at `F` is the rank of `G` less the rank of `F`. -/
private theorem faceRank_top_faceFigure_add :
    faceRank (⊤ : Face (faceFigure (G : Set V) F g)) + faceRank F = faceRank G := by
  have hFG : F ≤ G := Subtype.coe_le_coe.1 (hF.trans_subset (Set.sep_subset _ _))
  rw [← faceRank_faceFigureOrderIsoIcc_add hP hg hF ⟨G, hFG, le_rfl⟩]
  exact congrArg (· + _) (faceRank_congr (by simp))

/-- For faces `F < G` of a polytope the face figure of `G` at `F` is a polytope. -/
private theorem isPolytope_faceFigure_of_lt (hFG : F < G) :
    IsPolytope (faceFigure (G : Set V) F g) :=
  (hP.of_isFace G.2 (Face.nonempty_iff_ne_bot.2 hFG.ne_bot)).faceFigure hg
    (fun _ hp h ↦ hF ▸ ⟨hp, h⟩) hFG.not_ge

end Interval

/-! ### Polytopes of rank one and two -/

/-- A polytope whose only faces are `∅` and itself is a point, and has rank `1`. -/
private theorem IsPolytope.faceRank_top_eq_one (hP : IsPolytope P) (h : (⊥ : Face P) ⋖ ⊤) :
    faceRank (⊤ : Face P) = 1 := by
  have hsub : P.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.2 hxy)
    rw [map_sub, sub_ne_zero] at hl
    exact (h.eq_or_eq bot_le le_top).elim (hP.maxFace_ne_bot l) fun htop ↦
      hl (maxFace_eq_top_iff.1 htop x hx y hy)
  have hfin := hP.finiteDimensional_vectorSpan_of_subset subset_rfl
  rw [faceRank_top hP.nonempty, polytopeDim_eq_zero_iff.2 hsub]

/-- A polytope of rank `2` is a segment: it has exactly two faces of rank `1`. -/
private theorem IsPolytope.exists_faceRank_eq_one_iff (hP : IsPolytope P)
    (h : faceRank (⊤ : Face P) = 2) :
    ∃ A B : Face P, A ≠ B ∧ ∀ X : Face P, faceRank X = 1 ↔ X = A ∨ X = B := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) = 1 := by
    rw [faceRank_top hP.nonempty, polytopeDim] at h
    lia
  have hnt : P.Nontrivial := Set.not_subsingleton_iff.1 fun hsub ↦ by
    rw [vectorSpan_of_subsingleton ℝ hsub, finrank_bot] at hdim
    exact zero_ne_one hdim
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  have hv : y - x ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hy hx
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.2 hxy.symm)
  -- every functional is an affine function of `l` on `P`
  have hkey (m : V →ₗ[ℝ] ℝ) {z w : V} (hz : z ∈ P) (hw : w ∈ P) :
      m w - m z = (l w - l z) * m (y - x) := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim
      (x := ⟨y - x, hv⟩) (by simpa [Subtype.ext_iff, sub_eq_zero] using hxy.symm)
      ⟨w - z, vsub_mem_vectorSpan ℝ hw hz⟩
    have hc' : c • (y - x) = w - z := congrArg Subtype.val hc
    rw [← map_sub, ← map_sub, ← hc', map_smul, map_smul, hl, smul_eq_mul, smul_eq_mul, mul_one]
  have hlxy : l y - l x = 1 := by rw [← map_sub, hl]
  have hrk (m : V →ₗ[ℝ] ℝ) (hm : m x ≠ m y) : faceRank (maxFace P m) = 1 := by
    have h₀ := faceRank_eq_zero.not.2 (hP.maxFace_ne_bot m)
    have h₁ := hP.strictMono_faceRank
      (lt_top_iff_ne_top.2 fun htop ↦ hm (maxFace_eq_top_iff.1 htop x hx y hy))
    lia
  refine ⟨maxFace P l, maxFace P (-l), fun hAB ↦ ?_, fun X ↦ ⟨fun hX ↦ ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := Face.nonempty_iff_ne_bot.2 (hP.maxFace_ne_bot l)
    have hya := (mem_maxFace.1 ha).2 y hy
    rw [hAB] at ha
    have hax := (mem_maxFace.1 ha).2 x hx
    simp only [LinearMap.neg_apply] at hax
    linarith
  · obtain ⟨m, rfl⟩ := exists_eq_maxFace fun hXbot : X = ⊥ ↦ by simp [hXbot] at hX
    obtain hm | hm | hm := lt_trichotomy (m (y - x)) 0
    · refine Or.inr (Subtype.ext (Set.ext fun z ↦ ?_))
      rw [mem_maxFace, mem_maxFace]
      refine and_congr_right fun hz ↦ forall₂_congr fun w hw ↦ ?_
      rw [← sub_nonneg, hkey m hw hz, ← neg_mul_neg, mul_nonneg_iff_of_pos_right (neg_pos.2 hm)]
      simp
    · have hXtop : maxFace P m = ⊤ := maxFace_eq_top_iff.2 fun z hz w hw ↦ by
        rw [← sub_eq_zero, hkey m hw hz, hm, mul_zero]
      simp [hXtop, h] at hX
    · refine Or.inl (Subtype.ext (Set.ext fun z ↦ ?_))
      rw [mem_maxFace, mem_maxFace]
      refine and_congr_right fun hz ↦ forall₂_congr fun w hw ↦ ?_
      rw [← sub_nonneg, hkey m hw hz, mul_nonneg_iff_of_pos_right hm, sub_nonneg]
  · have hne : l x ≠ l y := by linarith
    rintro (rfl | rfl)
    · exact hrk l hne
    · exact hrk (-l) (by simpa using hne)

/-! ### The face lattice -/

/-- The rank of a face of a polytope goes up by `1` at each cover. -/
private theorem IsPolytope.faceRank_covBy (hP : IsPolytope P) {F G : Face P} (h : F ⋖ G) :
    faceRank G = faceRank F + 1 := by
  obtain ⟨g, hg, hF⟩ := isFace_iff_exists_affineMap.1 (F.2.mono G.2.subset h.le)
  have hQ := isPolytope_faceFigure_of_lt hP hg hF h.lt
  let e := faceFigureOrderIsoIcc hP hg hF
  have hcov : (⟨F, le_rfl, h.le⟩ : Set.Icc F G) ⋖ ⟨G, h.le, le_rfl⟩ :=
    h.of_image (OrderEmbedding.subtype _)
  have hbot : e ⟨F, le_rfl, h.le⟩ = ⊥ := faceRank_eq_zero.1 <| by
    simpa using faceRank_faceFigureOrderIsoIcc_add hP hg hF ⟨F, le_rfl, h.le⟩
  have htop : e ⟨G, h.le, le_rfl⟩ = ⊤ := Subtype.ext (by simp [e])
  rw [← faceRank_top_faceFigure_add hP hg hF,
    hQ.faceRank_top_eq_one (hbot ▸ htop ▸ (apply_covBy_apply_iff e).2 hcov), add_comm]

/-- Between two faces of a polytope whose ranks differ by `2` there are exactly two faces. -/
private theorem IsPolytope.exists_covBy_and_covBy_iff (hP : IsPolytope P) {F G : Face P}
    (hFG : F < G) (hrk : faceRank G = faceRank F + 2) :
    ∃ A B : Face P, A ≠ B ∧ ∀ X, (F ⋖ X ∧ X ⋖ G) ↔ X = A ∨ X = B := by
  obtain ⟨g, hg, hF⟩ := isFace_iff_exists_affineMap.1 (F.2.mono G.2.subset hFG.le)
  have htop := faceRank_top_faceFigure_add hP hg hF
  let e := faceFigureOrderIsoIcc hP hg hF
  obtain ⟨A, B, hAB, hiff⟩ :=
    (isPolytope_faceFigure_of_lt hP hg hF hFG).exists_faceRank_eq_one_iff (by lia)
  have hmid (X : Set.Icc F G) : (F ⋖ X.1 ∧ X.1 ⋖ G) ↔ faceRank (e X) = 1 := by
    have hX := faceRank_faceFigureOrderIsoIcc_add hP hg hF X
    have hmono := hP.strictMono_faceRank
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hcov := hP.faceRank_covBy h.1
      lia
    · exact ⟨hmono.covBy_of_apply_covBy_apply X.2.1 (Nat.covBy_iff_add_one_eq.2 (by lia)),
        hmono.covBy_of_apply_covBy_apply X.2.2 (Nat.covBy_iff_add_one_eq.2 (by lia))⟩
  refine ⟨e.symm A, e.symm B, fun h ↦ hAB (e.symm.injective (Subtype.ext h)),
    fun X ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · lift X to Set.Icc F G using ⟨h.1.le, h.2.le⟩
    simpa [Subtype.coe_inj, e.eq_symm_apply] using (hiff (e X)).1 ((hmid X).1 h)
  · rintro (rfl | rfl)
    · exact (hmid _).2 ((hiff _).2 (.inl (e.apply_symm_apply A)))
    · exact (hmid _).2 ((hiff _).2 (.inr (e.apply_symm_apply B)))

/-- A polytope has finitely many faces. -/
theorem IsPolytope.finite_face (hP : IsPolytope P) : Finite (Face P) :=
  hP.finite_setOfPred_isFace.to_subtype

/-- Bondarenko and Poliakova, proof of Proposition C, p. 4: between two neighbours of a flag there
is exactly one other face. With this property the faces of a polytope form a thin lattice, graded
by the rank `rk X = dim X + 1`. It is finite by `Convex.IsPolytope.finite_face`. -/
theorem IsPolytope.isThinLattice_faceRank (hP : IsPolytope P) :
    Order.IsThinLattice (faceRank : Face P → ℕ) := by
  have hfin := hP.finite_face
  refine .of_isGLB faceRank_bot hP.faceRank_covBy (fun F G ↦ ⟨F ⊓ G, isGLB_pair⟩)
    fun {F G H} hFG hGH ↦ ?_
  obtain ⟨A, B, hAB, hiff⟩ := hP.exists_covBy_and_covBy_iff (hFG.lt.trans hGH.lt)
    (by rw [hP.faceRank_covBy hGH, hP.faceRank_covBy hFG])
  obtain rfl | rfl := (hiff G).1 ⟨hFG, hGH⟩
  · exact ⟨B, ⟨hAB.symm, (hiff B).2 (Or.inr rfl)⟩, fun X hX ↦
      ((hiff X).1 hX.2).resolve_left hX.1⟩
  · exact ⟨A, ⟨hAB, (hiff A).2 (Or.inl rfl)⟩, fun X hX ↦
      ((hiff X).1 hX.2).resolve_right hX.1⟩

/-- A nonempty face of a polytope `P` contains a vertex, that is, an extreme point of `P`. -/
theorem IsPolytope.nonempty_inter_extremePoints {F : Set V} (hP : IsPolytope P) (hF : IsFace P F)
    (hne : F.Nonempty) : (F ∩ P.extremePoints ℝ).Nonempty := by
  have hL := hP.isThinLattice_faceRank
  have hfin := hP.finite_face
  -- A face `A` of rank `1` in `F` is a vertex of `P`.
  obtain ⟨A, hA, hAF⟩ := exists_covBy_le_of_lt (b := (⟨F, hF⟩ : Face P))
    (bot_lt_iff_ne_bot.2 (Face.nonempty_iff_ne_bot.1 hne))
  have hAne := Face.nonempty_iff_ne_bot.2 hA.lt.ne'
  have hdim : polytopeDim A.1 = 0 := by
    simpa [hL.rk_bot, faceRank_of_nonempty hAne] using hL.rk_covBy hA
  have hfinA := hP.finiteDimensional_vectorSpan_of_subset A.2.subset
  obtain ⟨x, hx, hAx⟩ := A.2.isExtreme.exists_eq_singleton_of_polytopeDim_eq_zero hAne hdim
  exact ⟨x, hAF (hAx.superset (Set.mem_singleton x)), hx⟩

end Convex
