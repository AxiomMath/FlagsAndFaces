module

public import Challenge.FlagsAndFaces
public import Mathlib.LinearAlgebra.AffineSpace.Homogenization
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.LinearAlgebra.AffineSpace.VectorSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The face figure of a convex polytope

Let `F` be a face of a set `P` in a real vector space `V`. An affine function `g` that is
nonnegative on `P` and vanishes on `P` exactly at the points of `F` is called here a function that
*cuts out* `F`. Such a `g` exists for every face, the empty face and `P` itself included: see
`Convex.isFace_iff_exists_affineMap`.

The face figure of `P` at `F` is the image of `P \ F` under the central projection from `F`. We
build it in the quotient of `Homogenization ℝ V` by the span of `F`: a point `p` of `P` outside `F`
goes to the class of `p`, divided by `g p`. If `P` is a polytope and `F ≠ P`, this is a polytope of
dimension `dim P - rk F`, where `rk F = dim F + 1` and `rk ∅ = 0`, and its faces correspond to the
faces of `P` that contain `F`. For a vertex `F` it is the vertex figure. For `F = ∅` it is a copy
of `P`, up to a projective transformation, so the empty face needs no separate treatment.

The function `g` is an argument of the definition. Another choice of `g` gives another set in the
same space, with the same ordered set of faces.

## Main definitions

* `Convex.faceFigureMap`: the central projection from `F`.
* `Convex.faceFigure`: the face figure.
* `Convex.faceFigureOrderIso`: the order isomorphism from the faces of `P` that contain `F` to the
  faces of the face figure.

## Main statements

* `Convex.convex_faceFigure`, `Convex.faceFigure_convexHull`: the face figure of a convex set is
  convex, and that of a convex hull is the convex hull of the projected points.
* `Convex.IsPolytope.faceFigure`: the face figure of a polytope at a face `F ≠ P` is a polytope.
* `Convex.IsFace.faceFigure`: a face of `P` that contains `F` gives a face of the face figure.
* `Convex.faceRank_faceFigureOrderIso_add`, `Convex.polytopeDim_faceFigure_add`: the isomorphism
  lowers each rank by the rank of `F`, and the dimension of the face figure is `dim P - rk F`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Convex

open Homogenization Module
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P F G : Set V} {g : V →ᵃ[ℝ] ℝ} {x : V}

/-! ### The face figure -/

/-- The central projection from `F` to the face figure: `p` goes to its class in the homogenization
of `V` modulo the span of `F`, divided by `g p`. It is used for `0 < g p` only. -/
noncomputable def faceFigureMap (F : Set V) (g : V →ᵃ[ℝ] ℝ) (p : V) :
    Homogenization ℝ V ⧸ Submodule.span ℝ (ofPoint (R := ℝ) '' F) :=
  (g p)⁻¹ • Submodule.mkQ _ (ofPoint p)

/-- The face figure of `P` at `F`: the image of the part of `P` where `g` is positive under the
central projection from `F`. It is used for a face `F` of `P` and an affine function `g` that is
nonnegative on `P` and vanishes on `P` exactly at the points of `F`; by
`Convex.isFace_iff_exists_affineMap` there is one. The set depends on `g`, its ordered set of faces
does not (`Convex.faceFigureOrderIso`). -/
noncomputable def faceFigure (P F : Set V) (g : V →ᵃ[ℝ] ℝ) :
    Set (Homogenization ℝ V ⧸ Submodule.span ℝ (ofPoint (R := ℝ) '' F)) :=
  faceFigureMap F g '' {p ∈ P | 0 < g p}

/-- The points of the face figure are the projections of the points of `P` where `g` is positive. -/
theorem mem_faceFigure {y : Homogenization ℝ V ⧸ Submodule.span ℝ (ofPoint (R := ℝ) '' F)} :
    y ∈ faceFigure P F g ↔ ∃ p ∈ P, 0 < g p ∧ faceFigureMap F g p = y := by
  simp [faceFigure, and_assoc]

/-- The projection of a point of `P` where `g` is positive lies in the face figure. -/
theorem faceFigureMap_mem_faceFigure (hxP : x ∈ P) (hx : 0 < g x) :
    faceFigureMap F g x ∈ faceFigure P F g :=
  mem_faceFigure.2 ⟨x, hxP, hx, rfl⟩

/-- The face figure is monotone in `P`. -/
@[gcongr]
theorem faceFigure_mono (h : G ⊆ P) : faceFigure G F g ⊆ faceFigure P F g :=
  Set.image_mono fun _ hp ↦ ⟨h hp.1, hp.2⟩

/-- The defining equation of `Convex.faceFigureMap`, cleared of its denominator. -/
theorem smul_faceFigureMap (hx : g x ≠ 0) :
    g x • faceFigureMap F g x = Submodule.mkQ _ (ofPoint x) := by
  rw [faceFigureMap, smul_inv_smul₀ hx]

/-- The face figure of a convex set is convex. -/
theorem convex_faceFigure (hP : Convex ℝ P) : Convex ℝ (faceFigure P F g) := by
  refine convex_iff_forall_pos.2 ?_
  rintro _ ⟨p, ⟨hp, hgp⟩, rfl⟩ _ ⟨q, ⟨hq, hgq⟩, rfl⟩ a b ha hb hab
  set s := a * (g p)⁻¹ with hs
  set t := b * (g q)⁻¹ with ht
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hst := add_pos hs0 ht0
  have hsum : s / (s + t) + t / (s + t) = 1 := by field_simp
  have hr : g ((s / (s + t)) • p + (t / (s + t)) • q) = (s + t)⁻¹ := by
    have hsp : s * g p = a := by rw [hs, inv_mul_cancel_right₀ hgp.ne']
    have htq : t * g q = b := by rw [ht, inv_mul_cancel_right₀ hgq.ne']
    rw [Convex.combo_affine_apply hsum, smul_eq_mul, smul_eq_mul]
    field_simp
    linarith
  refine ⟨(s / (s + t)) • p + (t / (s + t)) • q,
    ⟨hP hp hq (by positivity) (by positivity) hsum, hr ▸ inv_pos.2 hst⟩, ?_⟩
  rw [faceFigureMap, hr, inv_inv, Convex.combo_affine_apply hsum, map_add, map_smul, map_smul,
    smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst.ne', mul_div_cancel₀ _ hst.ne',
    faceFigureMap, faceFigureMap, smul_smul, smul_smul]

/-- The face figure of a convex hull is the convex hull of the projected points. -/
theorem faceFigure_convexHull {S : Set V} (hg : ∀ p ∈ S, 0 ≤ g p) (hF : ∀ p ∈ S, g p = 0 → p ∈ F) :
    faceFigure (convexHull ℝ S) F g = convexHull ℝ (faceFigure S F g) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (faceFigure_mono (subset_convexHull ℝ S))
    (convex_faceFigure (convex_convexHull ℝ S)))
  set Q := convexHull ℝ (faceFigure S F g)
  have hQ : Convex ℝ Q := convex_convexHull ℝ _
  -- The points whose class lies in the multiple of `Q` by the value of `g`.
  let T : Set V := {p | 0 ≤ g p ∧ Submodule.mkQ _ (ofPoint p) ∈ g p • Q}
  have hT : Convex ℝ T := by
    rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    have hp0 := mul_nonneg ha hp
    have hq0 := mul_nonneg hb hq
    rw [Set.mem_ofPred_eq, Convex.combo_affine_apply hab, Convex.combo_affine_apply hab,
      smul_eq_mul, smul_eq_mul, hQ.add_smul hp0 hq0, map_add, map_smul, map_smul, mul_smul,
      mul_smul]
    exact ⟨add_nonneg hp0 hq0,
      Set.add_mem_add (Set.smul_mem_smul_set hp') (Set.smul_mem_smul_set hq')⟩
  rintro _ ⟨p, ⟨hp, hgp⟩, rfl⟩
  have hQne : Q.Nonempty := by
    obtain ⟨q, hq, hgq⟩ : ∃ q ∈ S, 0 < g q := by
      by_contra! h
      exact hgp.not_ge (convexHull_min h ((convex_Iic (0 : ℝ)).affine_preimage g) hp)
    exact ⟨_, subset_convexHull ℝ _ (faceFigureMap_mem_faceFigure hq hgq)⟩
  refine (Set.mem_smul_set_iff_inv_smul_mem₀ hgp.ne' _ _).1
    (convexHull_min (t := T) (fun q hq ↦ ⟨hg q hq, ?_⟩) hT hp).2
  obtain h | h := (hg q hq).eq_or_lt
  · rw [← h, Set.zero_smul_set hQne, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (Set.mem_image_of_mem _ (hF q hq h.symm)))]
    exact Set.zero_mem_zero
  · rw [← smul_faceFigureMap h.ne']
    exact Set.smul_mem_smul_set (subset_convexHull ℝ _ (faceFigureMap_mem_faceFigure hq h))

/-- The face figure of a polytope `P` at a face `F ≠ P` is a polytope. It is enough that `F`
contains the zeros of `g` in `P` and does not contain `P`. -/
protected theorem IsPolytope.faceFigure (hP : IsPolytope P) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hF : ∀ p ∈ P, g p = 0 → p ∈ F) (hne : ¬ P ⊆ F) : IsPolytope (faceFigure P F g) := by
  obtain ⟨-, S, hS⟩ := isPolytope_iff.1 hP
  have hSP : (S : Set V) ⊆ P := hS ▸ subset_convexHull ℝ _
  have hfin : (faceFigure (S : Set V) F g).Finite := (S.finite_toSet.sep fun p ↦ 0 < g p).image _
  refine isPolytope_iff.2 ⟨?_, hfin.toFinset, ?_⟩
  · obtain ⟨p, hp, hpF⟩ := Set.not_subset.1 hne
    exact ⟨_, faceFigureMap_mem_faceFigure hp ((hg p hp).lt_of_ne' fun h ↦ hpF (hF p hp h))⟩
  · rw [hfin.coe_toFinset, ← faceFigure_convexHull (fun p hp ↦ hg p (hSP hp))
      (fun p hp ↦ hF p (hSP hp)), ← hS]

/-! ### The faces of the face figure -/

/-- An affine function `m` that vanishes on `F` descends to a linear functional on the space of the
face figure. -/
private theorem exists_apply_faceFigureMap_eq {m : V →ᵃ[ℝ] ℝ} (hm : ∀ x ∈ F, m x = 0) :
    ∃ n : Homogenization ℝ V ⧸ Submodule.span ℝ (ofPoint (R := ℝ) '' F) →ₗ[ℝ] ℝ,
      ∀ (g : V →ᵃ[ℝ] ℝ) (x : V), n (faceFigureMap F g x) = (g x)⁻¹ * m x :=
  ⟨Submodule.liftQ _ (Homogenization.lift m)
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun x hx ↦ by simp [hm x hx])),
    fun g x ↦ by simp [faceFigureMap]⟩

/-- A face `G` of `P` that contains `F` is determined by its image in the face figure. -/
theorem faceFigureMap_mem_faceFigure_iff (hG : IsFace P G) (hFG : F ⊆ G) (hxP : x ∈ P)
    (hx : 0 < g x) : faceFigureMap F g x ∈ faceFigure G F g ↔ x ∈ G := by
  refine ⟨fun h ↦ ?_, fun h ↦ faceFigureMap_mem_faceFigure h hx⟩
  obtain ⟨m, -, rfl⟩ := isFace_iff_exists_affineMap.1 hG
  obtain ⟨n, hn⟩ := exists_apply_faceFigureMap_eq fun z hz ↦ (hFG hz).2
  obtain ⟨y, hy, -, hyx⟩ := mem_faceFigure.1 h
  have h0 := congrArg n hyx
  rw [hn, hn, hy.2, mul_zero, zero_eq_mul, or_iff_right (inv_pos.2 hx).ne'] at h0
  exact ⟨hxP, h0⟩

/-- A face of `P` that contains `F` gives a face of the face figure. -/
protected theorem IsFace.faceFigure (hG : IsFace P G) (hFG : F ⊆ G) :
    IsFace (faceFigure P F g) (faceFigure G F g) := by
  obtain ⟨m, hm, hGm⟩ := isFace_iff_exists_affineMap.1 hG
  obtain ⟨n, hn⟩ := exists_apply_faceFigureMap_eq fun z hz ↦
    (hGm ▸ hFG hz : z ∈ {p ∈ P | m p = 0}).2
  refine isFace_iff_exists_affineMap.2 ⟨n.toAffineMap, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, ⟨hp, hgp⟩, rfl⟩
    rw [LinearMap.coe_toAffineMap, hn]
    exact mul_nonneg (inv_pos.2 hgp).le (hm p hp)
  · intro y hy
    refine ⟨faceFigure_mono hG.subset hy, ?_⟩
    obtain ⟨p, hp, -, rfl⟩ := mem_faceFigure.1 hy
    rw [hGm] at hp
    rw [LinearMap.coe_toAffineMap, hn, hp.2, mul_zero]
  · rintro _ ⟨⟨p, ⟨hp, hgp⟩, rfl⟩, h⟩
    rw [LinearMap.coe_toAffineMap, hn, mul_eq_zero, or_iff_right (inv_pos.2 hgp).ne'] at h
    exact faceFigureMap_mem_faceFigure (hGm ▸ ⟨hp, h⟩) hgp

/-- The points of `P` that lie in `F` or project into a face `H` of the face figure form a face
of `P`. -/
private theorem isFace_setOfPred_faceFigureMap_mem (hg : ∀ p ∈ P, 0 ≤ g p)
    (hF : F = {p ∈ P | g p = 0})
    {H : Set (Homogenization ℝ V ⧸ Submodule.span ℝ (ofPoint (R := ℝ) '' F))}
    (hH : IsFace (faceFigure P F g) H) :
    IsFace P {p ∈ P | 0 < g p → faceFigureMap F g p ∈ H} := by
  obtain ⟨h, hh, hHh⟩ := isFace_iff_exists_affineMap.1 hH
  let m : V →ᵃ[ℝ] ℝ := (h.linear ∘ₗ Submodule.mkQ _).toAffineMap.comp ofPoint + h 0 • g
  have hm (p : V) : m p = h.linear (Submodule.mkQ _ (ofPoint p)) + h 0 * g p := by simp [m]
  have hm0 {p : V} (hp : p ∈ P) (hgp : g p = 0) : m p = 0 := by
    have hpF : p ∈ F := hF ▸ ⟨hp, hgp⟩
    rw [hm, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (Set.mem_image_of_mem _ hpF)), hgp, map_zero, mul_zero, add_zero]
  have hmpos {p : V} (hgp : 0 < g p) : m p = g p * h (faceFigureMap F g p) := by
    rw [hm, ← smul_faceFigureMap hgp.ne', map_smul, smul_eq_mul,
      congrFun h.decomp (faceFigureMap F g p), Pi.add_apply]
    ring
  refine isFace_iff_exists_affineMap.2 ⟨m, fun p hp ↦ ?_,
    Set.ext fun p ↦ and_congr_right fun hp ↦ ?_⟩
  · obtain hgp | hgp := (hg p hp).eq_or_lt
    · exact (hm0 hp hgp.symm).ge
    · exact hmpos hgp ▸ mul_nonneg hgp.le (hh _ (faceFigureMap_mem_faceFigure hp hgp))
  · obtain hgp | hgp := (hg p hp).eq_or_lt
    · simp [hm0 hp hgp.symm, ← hgp]
    · simp [hmpos hgp, hgp, hgp.ne', hHh, faceFigureMap_mem_faceFigure hp hgp]

/-- The faces of `P` that contain the face `F` correspond, as an ordered set, to the faces of the
face figure of `P` at `F`. Here `g` is an affine function that is nonnegative on `P` and vanishes on
`P` exactly at the points of `F`. The face `F` may be empty, and it may be `P`. -/
noncomputable def faceFigureOrderIso (F : Face P) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hF : (F : Set V) = {p ∈ P | g p = 0}) : Set.Ici F ≃o Face (faceFigure P F g) where
  toFun G := ⟨faceFigure ((G : Face P) : Set V) (F : Set V) g, G.1.2.faceFigure G.2⟩
  invFun H := ⟨⟨_, isFace_setOfPred_faceFigureMap_mem hg hF H.2⟩, fun p hp ↦
    have hp' : p ∈ {p ∈ P | g p = 0} := hF ▸ hp
    ⟨hp'.1, fun h ↦ absurd hp'.2 h.ne'⟩⟩
  left_inv G := by
    refine Subtype.ext (Subtype.ext (Set.ext fun p ↦ ⟨fun ⟨hp, h⟩ ↦ ?_, fun hp ↦ ?_⟩))
    · obtain hgp | hgp := (hg p hp).eq_or_lt
      · exact G.2 (hF ▸ ⟨hp, hgp.symm⟩ : p ∈ (F : Set V))
      · exact (faceFigureMap_mem_faceFigure_iff G.1.2 G.2 hp hgp).1 (h hgp)
    · exact ⟨G.1.2.subset hp, faceFigureMap_mem_faceFigure hp⟩
  right_inv H := by
    refine Subtype.ext (Set.Subset.antisymm ?_ fun y hy ↦ ?_)
    · rintro _ ⟨p, ⟨⟨-, h⟩, hgp⟩, rfl⟩
      exact h hgp
    · obtain ⟨p, hp, hgp, rfl⟩ := mem_faceFigure.1 (H.2.subset hy)
      exact faceFigureMap_mem_faceFigure ⟨hp, fun _ ↦ hy⟩ hgp
  map_rel_iff' {G G'} := by
    refine ⟨fun h p hp ↦ ?_, fun h ↦ faceFigure_mono h⟩
    have hpP := G.1.2.subset hp
    obtain hgp | hgp := (hg p hpP).eq_or_lt
    · exact G'.2 (hF ▸ ⟨hpP, hgp.symm⟩ : p ∈ (F : Set V))
    · exact (faceFigureMap_mem_faceFigure_iff G'.1.2 G'.2 hpP hgp).1
        (h (faceFigureMap_mem_faceFigure hp hgp))

section OrderIso

variable {F : Face P} (hg : ∀ p ∈ P, 0 ≤ g p) (hF : (F : Set V) = {p ∈ P | g p = 0})

/-- The isomorphism `Convex.faceFigureOrderIso` carries a face `G` to the face figure of `G`. -/
@[simp]
theorem coe_faceFigureOrderIso_apply (G : Set.Ici F) :
    (faceFigureOrderIso F hg hF G : Set _) = faceFigure (G : Face P) F g := by
  rfl

/-- The inverse of `Convex.faceFigureOrderIso` carries a face `H` of the face figure to the set of
the points of `P` that lie in `F` or project into `H`. -/
@[simp]
theorem mem_faceFigureOrderIso_symm_apply {H : Face (faceFigure P F g)} :
    x ∈ (((faceFigureOrderIso F hg hF).symm H : Face P) : Set V) ↔
      x ∈ P ∧ (0 < g x → faceFigureMap F g x ∈ (H : Set _)) := Iff.rfl

/-! ### Rank and dimension -/

/-- If a linear functional has a constant value other than `0` on a face, then the rank of the face
is the dimension of its span. -/
private theorem faceRank_eq_finrank_span {X : Face P} {φ : V →ₗ[ℝ] ℝ} {a : ℝ} (ha : a ≠ 0)
    (hφ : ∀ x ∈ (X : Set V), φ x = a) [FiniteDimensional ℝ (Submodule.span ℝ (X : Set V))] :
    faceRank X = finrank ℝ (Submodule.span ℝ (X : Set V)) := by
  obtain h | h := (X : Set V).eq_empty_or_nonempty
  · rw [faceRank_eq_zero.2 (Subtype.ext (h.trans Face.coe_bot.symm)), h, Submodule.span_empty,
      finrank_bot]
  · rw [faceRank_of_nonempty h, polytopeDim,
      finrank_span_eq_finrank_vectorSpan_add_one ha hφ h]

/-- The span of a set in the homogenization has finite dimension if its affine hull has. -/
private theorem finiteDimensional_span_ofPoint [FiniteDimensional ℝ (vectorSpan ℝ G)] :
    FiniteDimensional ℝ (Submodule.span ℝ (ofPoint (R := ℝ) '' G)) := by
  obtain rfl | ⟨x, hx⟩ := G.eq_empty_or_nonempty
  · rw [Set.image_empty, Submodule.span_empty]
    infer_instance
  refine Submodule.finiteDimensional_of_le (S₂ := (vectorSpan ℝ G).map (ofVector (P := V)) ⊔
    Submodule.span ℝ {ofPoint x}) (Submodule.span_le.2 (Set.image_subset_iff.2 fun p hp ↦ ?_))
  rw [Set.mem_preimage, ← sub_add_cancel (ofPoint p) (ofPoint x), ← ofVector_vsub]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hp hx))
    (Submodule.mem_span_singleton_self _)

/-- The rank of a face is the dimension of its span in the homogenization. -/
private theorem faceRank_eq_finrank_span_ofPoint (X : Face P)
    [FiniteDimensional ℝ (vectorSpan ℝ (X : Set V))] :
    faceRank X = finrank ℝ (Submodule.span ℝ (ofPoint (R := ℝ) '' (X : Set V))) := by
  have hfin := finiteDimensional_span_ofPoint (G := (X : Set V))
  let Y : Face (ofPoint (R := ℝ) '' P) := ⟨_, X.2.image ofPoint_injective⟩
  have hXY : faceRank X = faceRank Y := by
    obtain rfl | h := eq_or_ne X ⊥
    · rw [faceRank_bot, eq_comm, faceRank_eq_zero]
      exact Subtype.ext (by simp [Y])
    · have h' := Face.nonempty_iff_ne_bot.2 h
      rw [faceRank_of_nonempty h', faceRank_of_nonempty (h'.image _),
        polytopeDim_image ofPoint_injective]
  exact hXY.trans (faceRank_eq_finrank_span (φ := weight) one_ne_zero (by simp [Y]))

/-- The span of the face figure is the image of the span of `P` in the homogenization. -/
private theorem span_faceFigure {F : Set V} (hg : ∀ p ∈ P, 0 ≤ g p)
    (hF : ∀ p ∈ P, g p = 0 → p ∈ F) :
    Submodule.span ℝ (faceFigure P F g) =
      (Submodule.span ℝ (ofPoint (R := ℝ) '' P)).map (Submodule.mkQ _) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact Submodule.smul_mem _ _
      (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_image_of_mem _ hp)))
  · rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain h | h := (hg p hp).eq_or_lt
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span (Set.mem_image_of_mem _ (hF p hp h.symm)))]
      exact Submodule.zero_mem _
    · rw [← smul_faceFigureMap h.ne']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (faceFigureMap_mem_faceFigure hp h))

/-- The isomorphism `Convex.faceFigureOrderIso` lowers the rank of each face `G` whose affine hull
has finite dimension by the rank of `F`. For a polytope `P` and `F ≠ P` the face figure is a
polytope (`Convex.IsPolytope.faceFigure`), so the interval `[F, P]` of faces of `P` has the rank
`rk P - rk F` and has vertices, as the faces of a polytope of that rank have: Bondarenko and
Poliakova, Section 3, p. 4, "Weights". -/
theorem faceRank_faceFigureOrderIso_add (G : Set.Ici F)
    [FiniteDimensional ℝ (vectorSpan ℝ ((G : Face P) : Set V))] :
    faceRank (faceFigureOrderIso F hg hF G) + faceRank F = faceRank (G : Face P) := by
  have hGP := G.1.2.subset
  have hFG : (F : Set V) ⊆ G.1 := G.2
  have hFfin : FiniteDimensional ℝ (vectorSpan ℝ (F : Set V)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hFG)
  have hGfin' := finiteDimensional_span_ofPoint (G := (G.1 : Set V))
  have hspan : Submodule.span ℝ (faceFigureOrderIso F hg hF G).1 =
      (Submodule.span ℝ (ofPoint (R := ℝ) '' (G.1 : Set V))).map (Submodule.mkQ _) := by
    rw [coe_faceFigureOrderIso_apply]
    exact span_faceFigure (fun p hp ↦ hg p (hGP hp)) fun p hp h ↦ hF ▸ ⟨hGP hp, h⟩
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (faceFigureOrderIso F hg hF G).1) := by
    rw [hspan]
    infer_instance
  -- The functional that `g` induces has the value `1` on the face figure.
  obtain ⟨n, hn⟩ := exists_apply_faceFigureMap_eq fun x hx ↦
    (hF ▸ hx : x ∈ {p ∈ P | g p = 0}).2
  have hn1 : ∀ y ∈ (faceFigureOrderIso F hg hF G).1, n y = 1 := by
    rintro _ ⟨p, ⟨-, hgp⟩, rfl⟩
    rw [hn, inv_mul_cancel₀ hgp.ne']
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Submodule.span ℝ (ofPoint (R := ℝ) '' (F : Set V))).mkQ.domRestrict
      (Submodule.span ℝ (ofPoint (R := ℝ) '' (G.1 : Set V))))
  rwa [LinearMap.range_domRestrict, ← hspan, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (Submodule.span_mono (Set.image_mono hFG))).finrank_eq,
    ← faceRank_eq_finrank_span one_ne_zero hn1, ← faceRank_eq_finrank_span_ofPoint,
    ← faceRank_eq_finrank_span_ofPoint] at h

include hg hF in
/-- The dimension of the face figure at a face `F ≠ P` is the dimension of `P` less the rank
`dim F + 1` of `F`. -/
theorem polytopeDim_faceFigure_add [FiniteDimensional ℝ (vectorSpan ℝ P)] (hne : F ≠ ⊤) :
    polytopeDim (faceFigure P F g) + faceRank F = polytopeDim P := by
  have htop : faceFigureOrderIso F hg hF ⊤ = ⊤ := map_top _
  have hP : P.Nonempty := by
    simpa using Face.nonempty_iff_ne_bot.2 (bot_le.trans_lt hne.lt_top).ne'
  have hQ : (faceFigure P F g).Nonempty := by
    have h := (faceFigureOrderIso F hg hF).injective.ne (a₁ := ⟨F, Set.self_mem_Ici⟩) (a₂ := ⊤)
      fun h ↦ hne (congrArg Subtype.val h)
    rw [htop] at h
    simpa using Face.nonempty_iff_ne_bot.2 (bot_le.trans_lt h.lt_top).ne'
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ (((⊤ : Set.Ici F) : Face P) : Set V)) := by
    rwa [Set.Ici.coe_top, Face.coe_top]
  have h := faceRank_faceFigureOrderIso_add hg hF ⊤
  rw [htop, faceRank_top hQ, Set.Ici.coe_top, faceRank_top hP] at h
  lia

end OrderIso

end Convex
