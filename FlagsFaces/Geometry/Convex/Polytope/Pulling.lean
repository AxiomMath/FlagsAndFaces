module

public import FlagsFaces.Geometry.Convex.Polytope.Face
public import FlagsFaces.Geometry.Convex.Polytope.LeastVertex
import FlagsFaces.Geometry.Convex.Cone.DualFinite
import FlagsFaces.Geometry.Convex.Polytope.FaceLattice
import FlagsFaces.Order.FaceLattice.Flags
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The pulling simplices of a polytope cover it

Let `P` be a convex polytope with a labeling `v` of its vertices, and let `v(F)` be the vertex of
least index in the face `F`. A complete flag `F_0 ⊂ ... ⊂ F_d = P` has the pulling simplex
`Δ_v(F) = conv {v(F_0), ..., v(F_d)}`, which may be degenerate. The polytope is the union of these
simplices over all its complete flags.

## Main statements

* `Convex.IsPolytope.exists_dual_forall_le`: if a polytope does not reach beyond its point `z` in
  the direction `w`, then some linear functional is greatest at `z` and positive at `w`.
* `Convex.IsPolytope.exists_isFace_mem_segment`: the ray from a point `p` through another point of a
  polytope leaves the polytope in a face that does not contain `p`.
* `Convex.IsPolytope.eq_iUnion_convexHull_flagVertex`: a polytope `P` of dimension at most `d` in a
  real vector space is the union of the simplices `Δ_v(F)`.

## Implementation notes

* A complete flag is an element `C` of `Order.rankFlags faceRank ⊥ ⊤`, and its face `F_k` is
  `C (k + 1)`, since the empty face stands in front. The vertex `v(F_k)` is `flagVertex v _ _ k`.
* `P` may have a dimension smaller than `d`. Then `C` is constant from `P` on, and the last points
  `v(F_k)` are equal.
* The vector space carries no topology. Where the proof needs a compact set, it takes one in the
  space `S → ℝ` of the coefficients of the finite set `S` whose convex hull is `P`.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Section 2
-/

public section

namespace Convex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}

/-- If no point of the polytope `P` lies beyond `z ∈ P` in the direction `w`, then some linear
functional is greatest on `P` at `z` and positive at `w`. -/
theorem IsPolytope.exists_dual_forall_le (hP : IsPolytope P) {z w : V} (hz : z ∈ P)
    (hw : ∀ c : ℝ, 0 < c → z + c • w ∉ P) :
    ∃ l : V →ₗ[ℝ] ℝ, (∀ y ∈ P, l y ≤ l z) ∧ 0 < l w := by
  obtain ⟨-, S, rfl⟩ := isPolytope_iff.1 hP
  by_contra! h
  have hK := (convex_convexHull ℝ (S : Set V)).translate_preimage_right z
  have hmem : w ∈ PointedCone.hull ℝ ((fun s ↦ s - z) '' S) :=
    (PointedCone.mem_hull_iff_forall_dual (S.finite_toSet.image _)).2 fun l hl ↦ by
      simpa using h (-l) fun y hy ↦
        convexHull_min (fun s hs ↦ by simpa using hl _ (Set.mem_image_of_mem _ hs))
          (convex_halfSpace_le (-l).isLinear ((-l) z)) hy
  let K := ConvexCone.hull ℝ ((fun x ↦ z + x) ⁻¹' convexHull ℝ (S : Set V))
  have hK0 : K.Pointed := ConvexCone.subset_hull (by simpa using hz)
  have hwK : w ∈ K.toPointedCone hK0 := by
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨s, hs, rfl⟩
    exact ConvexCone.subset_hull (by simpa using subset_convexHull ℝ _ hs)
  obtain ⟨c, hc, y, hy, rfl⟩ := (ConvexCone.mem_hull_of_convex hK).1 hwK
  exact hw c⁻¹ (inv_pos.2 hc) (by simpa [hc.ne'] using hy)

/-- The line from a point `p` to another point `x` of a polytope has a last point in the
polytope. -/
private theorem IsPolytope.exists_lineMap_mem_forall_le (hP : IsPolytope P) {p x : V} (hx : x ∈ P)
    (hxp : x ≠ p) :
    ∃ r : ℝ, AffineMap.lineMap p x r ∈ P ∧ ∀ c : ℝ, AffineMap.lineMap p x c ∈ P → c ≤ r := by
  classical
  obtain ⟨-, S, rfl⟩ := isPolytope_iff.1 hP
  -- The polytope is the image of a compact set `Q` under the linear map `f`.
  let f : (S → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ Subtype.val
  let Q : Set (S → ℝ) := convexHull ℝ (Set.range fun s ↦ Pi.single s 1)
  have hQ : f '' Q = convexHull ℝ (S : Set V) := by
    rw [f.image_convexHull, ← Set.range_comp]
    congr 1
    ext y
    simp [f]
  have hline : IsClosed (f ⁻¹' line[ℝ, p, x]) :=
    (line[ℝ, p, x].comap f.toAffineMap).closed_of_finiteDimensional
  obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.2 hxp)
  have hmc (c : ℝ) : m (AffineMap.lineMap p x c) = c + m p := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, hm, smul_eq_mul,
      mul_one]
  rw [← hQ] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨u, ⟨hu, huL⟩, hmax⟩ :=
    (((Set.finite_range _).isCompact_convexHull ℝ).inter_right hline).exists_isMaxOn
      ⟨t, ht, right_mem_affineSpan_pair ℝ p (f t)⟩
      (m ∘ₗ f).continuous_of_finiteDimensional.continuousOn
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 huL
  refine ⟨r, ⟨u, hu, hr.symm⟩, fun c ⟨s, hs, hsc⟩ ↦ ?_⟩
  have h : m (f s) ≤ m (f u) := hmax ⟨hs, mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨c, hsc.symm⟩⟩
  rwa [hsc, ← hr, hmc, hmc, add_le_add_iff_right] at h

/-- The ray from a point `p` through another point `x` of a polytope leaves the polytope in a point
`z` of a face that does not contain `p`. The point `p` need not lie in the polytope. -/
theorem IsPolytope.exists_isFace_mem_segment (hP : IsPolytope P) {p x : V} (hx : x ∈ P)
    (hxp : x ≠ p) : ∃ F z, IsFace P F ∧ p ∉ F ∧ z ∈ F ∧ x ∈ segment ℝ p z := by
  obtain ⟨r, hzP, hmax⟩ := hP.exists_lineMap_mem_forall_le hx hxp
  have hr : 1 ≤ r := hmax 1 (by simpa using hx)
  have hadd (c : ℝ) :
      AffineMap.lineMap p x (r + c) = AffineMap.lineMap p x r + c • (x - p) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  obtain ⟨l, hl, hlw⟩ := hP.exists_dual_forall_le (w := x - p) hzP fun c hc hmem ↦
    (lt_add_of_pos_right r hc).not_ge (hmax _ (by rwa [hadd]))
  refine ⟨_, _, isFace_setOfPred_forall_le P l, fun hpF ↦ ?_, ⟨hzP, hl⟩, ?_⟩
  · have h := hpF.2 _ hzP
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul,
      smul_eq_mul] at h
    linarith [mul_pos (zero_lt_one.trans_le hr) hlw]
  · rw [segment_eq_image_lineMap]
    refine ⟨r⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hr⟩, ?_⟩
    simp [AffineMap.lineMap_apply, smul_smul, (zero_lt_one.trans_le hr).ne']

/-- Every point `x` of a face `G` of a polytope lies in the convex hull of the points
`v(F_0), ..., v(F_k)` for some complete flag `F_0 ⊂ ... ⊂ F_k = G`. -/
private theorem IsPolytope.exists_mem_convexHull_leastVertex {n : ℕ} (hP : IsPolytope P)
    (v : Fin n ≃ P.extremePoints ℝ) (G : Face P) {x : V} (hx : x ∈ (G : Set V)) :
    ∃ C ∈ Order.rankFlags (faceRank (P := P)) ⊥ G, x ∈ convexHull ℝ
      {y | ∃ (k : ℕ) (h : ((C k : Set V) ∩ P.extremePoints ℝ).Nonempty), leastVertex v h = y} := by
  have hL := hP.isThinLattice_faceRank
  have hfin := hP.finite_face
  induction G using WellFoundedLT.induction generalizing x with
  | ind G ih =>
    have hG := hP.nonempty_inter_extremePoints G.2 ⟨x, hx⟩
    have hmem {C : ℕ → Face P} (hC : C ∈ Order.rankFlags faceRank ⊥ G) :
        leastVertex v hG ∈
          {y | ∃ (k : ℕ) (h : ((C k : Set V) ∩ P.extremePoints ℝ).Nonempty), leastVertex v h = y} :=
      ⟨faceRank G, by simp [Order.apply_eq_of_mem_rankFlags hC (Nat.le_add_left _ _), hG]⟩
    obtain hxp | hxp := eq_or_ne x (leastVertex v hG)
    · obtain ⟨C, hC⟩ := hL.nonempty_rankFlags (bot_le (a := G))
      exact ⟨C, hC, subset_convexHull ℝ _ (hxp ▸ hmem hC)⟩
    obtain ⟨F, z, hF, hpF, hzF, hxz⟩ :=
      (hP.of_isFace G.2 ⟨x, hx⟩).exists_isFace_mem_segment hx hxp
    let F' : Face P := ⟨F, G.2.trans hF hP⟩
    have hlt : F' < G := lt_of_le_of_ne hF.subset fun h ↦
      hpF ((congrArg Subtype.val h).symm.subset (leastVertex_mem v hG).1)
    obtain ⟨C, hC, hzC⟩ := ih F' hlt hzF
    -- Continue the flag `C` from `F` to `G`.
    obtain ⟨E, hE⟩ := hL.nonempty_rankFlags hlt.le
    obtain ⟨D, ⟨hD, -⟩, hDC⟩ :=
      (Order.bijOn_rankFlags_prod faceRank ⊥ G F').surjOn (Set.mk_mem_prod hC hE)
    refine ⟨D, hD, (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (hmem hD))
      (convexHull_mono ?_ hzC) hxz⟩
    rintro _ ⟨k, h, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, D m = C k := ⟨_, congrFun (congrArg Prod.fst hDC) k⟩
    exact ⟨m, by simp [hm, h]⟩

/-- M. Winter, *A relation between Mahler volume and flag number for convex
polytopes*, arXiv:2610.09990v1, Section 2, p. 2. For a labeling `v` of the vertices of a convex
polytope `P` of dimension at most `d`, `P` is the union, over its complete flags `F`, of the
simplices `Δ_v(F) = conv {v(F_0), ..., v(F_d)}`, where `v(F_k)` is the vertex of least index in
`F_k`. The source also says that these simplices do not overlap; that is not stated here.

The source takes `P` in `ℝ^d` and of full dimension `d`. Here `P` lies in any real vector space. If
its dimension is smaller than `d`, then `F_k = P` from the dimension of `P` on. The affine hull of a
polytope has finite dimension, by `Convex.IsPolytope.finiteDimensional_vectorSpan_of_subset`; it is
an instance argument here, since `flagVertex` needs it. -/
theorem IsPolytope.eq_iUnion_convexHull_flagVertex [FiniteDimensional ℝ (vectorSpan ℝ P)] {d n : ℕ}
    (hP : IsPolytope P) (hd : polytopeDim P ≤ d) (v : Fin n ≃ P.extremePoints ℝ) :
    P = ⋃ (C) (hC : C ∈ Order.rankFlags (faceRank (P := P)) ⊥ ⊤),
      convexHull ℝ (Set.range fun k : Fin (d + 1) ↦ flagVertex v hP.nonempty hC k) := by
  have hrk := faceRank_top hP.nonempty
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun C hC ↦ convexHull_min
    (Set.range_subset_iff.2 fun k ↦ (flagVertex_mem v hP.nonempty hC k).2.1) hP.convex)
  obtain ⟨C, hC, hxC⟩ := hP.exists_mem_convexHull_leastVertex v ⊤ (Face.coe_top.symm.subset hx)
  refine Set.mem_iUnion₂.2 ⟨C, hC, convexHull_mono ?_ hxC⟩
  rintro _ ⟨k, h, rfl⟩
  cases k with
  | zero => simp [Order.apply_zero_of_mem_rankFlags hC] at h
  | succ k =>
    -- From the index `d + 1` on, the flag is constant.
    refine ⟨⟨min k d, by lia⟩, flagVertex_eq_leastVertex v hP.nonempty hC h ?_⟩
    obtain hk | hk := le_total k d
    · simp [hk]
    · simp [hk, Order.apply_eq_of_mem_rankFlags hC (i := k + 1) (by lia),
        Order.apply_eq_of_mem_rankFlags hC (i := d + 1) (by lia)]

end Convex
