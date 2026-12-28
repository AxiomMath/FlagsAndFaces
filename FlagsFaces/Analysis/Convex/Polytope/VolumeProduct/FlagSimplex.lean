module

public import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Labeling
public import FlagsFaces.Analysis.Convex.SolidSimplex
import FlagsFaces.Analysis.Convex.Polar
import FlagsFaces.Analysis.InnerProductSpace.LinearMap
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.LinearAlgebra.AffineSpace.VectorSpan
import FlagsFaces.Order.FaceLattice.Flags
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The simplices of a flag

Let `P` be a convex polytope in `ℝ^d`, let `F_0 ⊂ F_1 ⊂ ... ⊂ F_d = P` be a complete flag of `P`,
and let `Q` be the polar of `P - P`. A labeling `v` of the vertices of `P` by `1, ..., n` cuts out
of `Q` the piece `Q_v` of those `t` for which `⟪t, v_1⟫ ≤ ... ≤ ⟪t, v_n⟫`. With `v(F)` for the
vertex of least index in the face `F`, the linear map `D_v` has the coordinates
`⟪t, v(F_{k-1}) - v(F_k)⟫` for `k = 1, ..., d`. The images `D_v Q_v`, one for each labeling `v`, lie
in the simplex `Δ_d = {x | 0 ≤ x_k, x_1 + ... + x_d ≤ 1}` and have disjoint interiors, so that their
volumes add up to at most the volume of `Δ_d`.

In Lean `v(F_k)`, `Q_v` and `D_v` are `flagVertex v hP hC k`, `labelingPolar v` and
`flagMap v hP hC`, and the simplex `Δ_d` is `solidSimplex (Fin d)`.

## Main statements

* `image_flagMap_subset_solidSimplex`: `D_v Q_v ⊆ Δ_d`.
* `disjoint_interior_image_flagMap`: for `v ≠ w` the interiors of `D_v Q_v` and `D_w Q_w` are
  disjoint.
* `sum_volume_image_flagMap_le`: the volumes of the sets `D_v Q_v` add up to at most the volume of
  `Δ_d`.

## Implementation notes

* The source takes a convex polytope `P` of full dimension `d`. The three statements need less: they
  hold for every nonempty set `P` with a complete flag `C` and a labeling of its finitely many
  extreme points, which are called its vertices here. If `P` has a dimension smaller than `d`, then
  `C` is constant from `P` on, the last coordinate of `D_v` is `0`, and the sets `D_v Q_v` have
  empty interior and volume `0`.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Sections 2 and 3
-/

public section

open Convex MeasureTheory
open scoped RealInnerProductSpace

section Faces

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {C : ℕ → Face P}

/-- Along a complete flag the dimension goes up by `1` until the flag is constant. -/
private theorem eq_or_polytopeDim_eq_of_mem_rankFlags (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤)
    (k : ℕ) : C (k + 1) = C (k + 2) ∨
      polytopeDim (C (k + 2) : Set V) = polytopeDim (C (k + 1) : Set V) + 1 := by
  have hbot := faceRank_bot (P := P)
  obtain hk | hk := le_total (faceRank (⊤ : Face P)) (faceRank (⊥ : Face P) + (k + 1))
  · exact .inl ((Order.apply_eq_of_mem_rankFlags hC hk).trans
      (Order.apply_eq_of_mem_rankFlags hC (i := k + 2) (by lia)).symm)
  obtain hk | hk := hk.eq_or_lt
  · exact .inl ((Order.apply_eq_of_mem_rankFlags hC hk.ge).trans
      (Order.apply_eq_of_mem_rankFlags hC (i := k + 2) (by lia)).symm)
  have h₁ := Order.rk_apply_of_mem_rankFlags hC hk.le
  have h₂ := Order.rk_apply_of_mem_rankFlags hC (i := k + 2) hk
  have hne {i : ℕ} (hi : faceRank (C i) ≠ 0) : (C i : Set V).Nonempty :=
    Face.nonempty_iff_ne_bot.2 (mt faceRank_eq_zero.2 hi)
  rw [faceRank_of_nonempty (hne (by lia))] at h₁ h₂
  exact .inr (by lia)

/-- Let `F` be a facet of the set `G ⊆ P`, cut out by a face of `P`, and let the linear functional
`l` have the constant value `c` on `F`. If `l` is at most `c` at one point of `G` outside `F` and at
least `c` at another, then `l` is `c` on all of `G`: both points lie on the same side of `F`. -/
private theorem Convex.IsFace.forall_eq_of_polytopeDim_eq {F G : Set V}
    (hF : IsFace P F) (hne : F.Nonempty) (hFG : F ⊆ G) (hGP : G ⊆ P)
    (hdim : polytopeDim G = polytopeDim F + 1) {l : V →ₗ[ℝ] ℝ} {c : ℝ} (hl : ∀ y ∈ F, l y = c)
    {a b : V} (ha : a ∈ G) (haF : a ∉ F) (hb : b ∈ G) (hbF : b ∉ F) (hac : l a ≤ c)
    (hcb : c ≤ l b) : ∀ y ∈ G, l y = c := by
  obtain ⟨f, hf⟩ := hne
  obtain ⟨g, hg⟩ := hF.exists_eq_setOfPred ⟨f, hf⟩
  have hmem {x : V} : x ∈ F ↔ x ∈ P ∧ ∀ y ∈ P, g y ≤ g x := by rw [hg, Set.mem_ofPred_eq]
  have hmax := (hmem.1 hf).2
  have hgF (x : V) (hx : x ∈ F) (y : V) (hy : y ∈ F) : g x = g y :=
    ((hmem.1 hy).2 x (hmem.1 hx).1).antisymm ((hmem.1 hx).2 y (hmem.1 hy).1)
  have hlt {y : V} (hy : y ∈ G) (hyF : y ∉ F) : 0 < g f - g y :=
    sub_pos.2 ((hmax y (hGP hy)).lt_of_ne fun h ↦
      hyF (hmem.2 ⟨hGP hy, fun z hz ↦ (hmax z hz).trans h.ge⟩))
  -- `l - c` is a multiple `m` of `g f - g` on `G`, since both vanish on `F`.
  obtain ⟨m, hm⟩ : ∃ m : ℝ, l a - c = m * (g f - g a) :=
    ⟨(l a - c) / (g f - g a), (div_mul_cancel₀ _ (hlt ha haF).ne').symm⟩
  have hsup : vectorSpan ℝ F ⊔ Submodule.span ℝ {a - f} = vectorSpan ℝ G := by
    have hle : vectorSpan ℝ F ⊔ Submodule.span ℝ {a - f} ≤ vectorSpan ℝ G :=
      sup_le (vectorSpan_mono ℝ hFG)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (vsub_mem_vectorSpan ℝ ha (hFG hf)))
    rw [polytopeDim, polytopeDim] at hdim
    have hfinG : FiniteDimensional ℝ (vectorSpan ℝ G) := Module.finite_of_finrank_pos (by lia)
    have hfin := Submodule.finiteDimensional_of_le hle
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have hlt' : vectorSpan ℝ F < vectorSpan ℝ F ⊔ Submodule.span ℝ {a - f} := by
      refine left_lt_sup.2 fun h ↦ (hlt ha haF).ne' ?_
      have h0 := LinearMap.vectorSpan_le_ker_iff.2 hgF (h (Submodule.mem_span_singleton_self _))
      rw [LinearMap.mem_ker, map_sub] at h0
      linarith
    have hrank := Submodule.finrank_lt_finrank_of_lt hlt'
    lia
  have hle : vectorSpan ℝ G ≤ (l + m • g).ker := by
    refine hsup ▸ sup_le (LinearMap.vectorSpan_le_ker_iff.2 fun x hx y hy ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · simp [hl x hx, hl y hy, hgF x hx y hy]
    · simp only [LinearMap.mem_ker, map_sub, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hl f hf]
      linarith
  have hkey {y : V} (hy : y ∈ G) : l y - c = m * (g f - g y) := by
    have h := LinearMap.vectorSpan_le_ker_iff.1 hle y hy f (hFG hf)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hl f hf] at h
    linarith
  have hm₁ : m ≤ 0 := by
    by_contra! h
    linarith [mul_pos h (hlt ha haF)]
  have hm₂ : 0 ≤ m := (mul_nonneg_iff_of_pos_right (hlt hb hbF)).1 (by linarith [hkey hb])
  intro y hy
  have h := hkey hy
  rwa [le_antisymm hm₁ hm₂, zero_mul, sub_eq_zero] at h

end Faces

variable {d n : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} {C : ℕ → Face P}

/-- If `D_v` is injective, then the vertex `v(F_{k+1})` does not lie in `F_k`: otherwise it is
`v(F_k)`, and a row of `D_v` is zero. -/
private theorem flagVertex_add_one_notMem {hP : P.Nonempty}
    {hC : C ∈ Order.rankFlags faceRank ⊥ ⊤} {v : Fin n ≃ P.extremePoints ℝ}
    (hv : Function.Injective (flagMap v hP hC)) (k : Fin d) :
    flagVertex v hP hC (k + 1) ∉ (C (k + 1) : Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 hv (EuclideanSpace.single k 1)
  have hsk := flagMap_apply v hP hC s k
  rw [hs, flagVertex_eq_flagVertex_add_one h] at hsk
  simp at hsk

/-- The main step of claim (ii): if `D_v t = D_w t'`, where `⟪t, ·⟫` grows along `v` and `⟪t', ·⟫`
grows along `w`, and `D_v` and `D_w` are injective, then `t = t'`. By induction on `k`, the
functional `⟪t - t', ·⟫` is constant on the face `F_k` of the flag. -/
private theorem eq_of_flagMap_eq {hP : P.Nonempty} {hC : C ∈ Order.rankFlags faceRank ⊥ ⊤}
    {v w : Fin n ≃ P.extremePoints ℝ} (hv : Function.Injective (flagMap v hP hC))
    (hw : Function.Injective (flagMap w hP hC)) {t t' : EuclideanSpace ℝ (Fin d)}
    (ht : Monotone fun i ↦ ⟪t, v i⟫) (ht' : Monotone fun i ↦ ⟪t', w i⟫)
    (h : flagMap v hP hC t = flagMap w hP hC t') : t = t' := by
  have hsub (k : ℕ) : (C (k + 1) : Set (EuclideanSpace ℝ (Fin d))) ⊆ C (k + 2) :=
    Order.monotone_of_mem_rankFlags hC (Nat.le_succ (k + 1))
  have hmem (u : Fin n ≃ P.extremePoints ℝ) := flagVertex_mem u hP hC
  have hcoord (k : ℕ) (hk : k < d) :
      ⟪t, flagVertex v hP hC k⟫ - ⟪t, flagVertex v hP hC (k + 1)⟫ =
        ⟪t', flagVertex w hP hC k⟫ - ⟪t', flagVertex w hP hC (k + 1)⟫ := by
    have hk' := congrArg (· ⟨k, hk⟩) h
    simpa [flagMap_apply, inner_sub_right] using hk'
  obtain ⟨p, -, hp⟩ := exists_eq_singleton_of_mem_rankFlags hP hC
  have hpoint (u : Fin n ≃ P.extremePoints ℝ) : flagVertex u hP hC 0 = p :=
    Set.mem_singleton_iff.1 (hp.subset (hmem u 0).1)
  have hvert (k : ℕ) (hk : k ≤ d) : ⟪t, flagVertex v hP hC k⟫ =
      ⟪t', flagVertex w hP hC k⟫ + (⟪t, p⟫ - ⟪t', p⟫) := by
    induction k with
    | zero => simp [hpoint]
    | succ k ih => linarith [ih (by lia), hcoord k hk]
  have hconst (k : ℕ) (hk : k ≤ d) :
      ∀ y ∈ (C (k + 1) : Set (EuclideanSpace ℝ (Fin d))),
        innerₛₗ ℝ (t - t') y = ⟪t, p⟫ - ⟪t', p⟫ := by
    induction k with
    | zero => simp [hp]
    | succ k ih =>
      have ih' := ih (by lia)
      obtain heq | hdim := eq_or_polytopeDim_eq_of_mem_rankFlags hC k
      · rwa [← heq]
      refine (C (k + 1)).2.forall_eq_of_polytopeDim_eq ⟨_, (hmem v k).1⟩ (hsub k)
        (C (k + 2)).2.subset hdim ih' (hmem v (k + 1)).1 (flagVertex_add_one_notMem hv ⟨k, hk⟩)
        (hmem w (k + 1)).1 (flagVertex_add_one_notMem hw ⟨k, hk⟩) ?_ ?_
      · rw [innerₛₗ_apply_apply, inner_sub_left]
        linarith [hvert (k + 1) hk,
          apply_flagVertex_le (f := (⟪t', ·⟫)) ht' hP hC (hmem v (k + 1))]
      · rw [innerₛₗ_apply_apply, inner_sub_left]
        linarith [hvert (k + 1) hk, apply_flagVertex_le (f := (⟪t, ·⟫)) ht hP hC (hmem w (k + 1))]
  refine sub_eq_zero.1 (hv ?_)
  ext k
  have h₁ := hconst (k + 1) k.2 _ (hsub k (hmem v k).1)
  have h₂ := hconst (k + 1) k.2 _ (hmem v (k + 1)).1
  rw [innerₛₗ_apply_apply] at h₁ h₂
  rw [flagMap_apply, inner_sub_right, h₁, h₂, sub_self, map_zero, PiLp.zero_apply]

/-- In the interior of `Q_v` the inequalities between different vertices are strict. -/
private theorem strictMono_inner_of_mem_interior {v : Fin n ≃ P.extremePoints ℝ}
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ interior (labelingPolar v)) :
    StrictMono fun i ↦ ⟪t, v i⟫ := by
  intro i j hij
  have hne : (v j : EuclideanSpace ℝ (Fin d)) - v i ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hij.ne' (v.injective (Subtype.ext h))
  have hsub : labelingPolar v ⊆ {s | 0 ≤ ⟪s, v j - v i⟫} := fun s hs ↦ by
    simpa [inner_sub_right] using (mem_labelingPolar.1 hs).2 hij.le
  have hpos := interior_mono hsub ht
  rw [interior_setOfPred_le_inner hne] at hpos
  simpa [inner_sub_right] using hpos

/-- M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
arXiv:2610.09990v1, claim (i) in the proof of Lemma 4, p. 3. For a complete flag `C` of `P`
and a labeling `v` of the vertices of `P`, `D_v Q_v` lies in the simplex `Δ_d`. The source takes a
convex polytope `P` of full dimension `d`; that `P` is nonempty is enough. -/
theorem image_flagMap_subset_solidSimplex (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) (v : Fin n ≃ P.extremePoints ℝ) :
    flagMap v hP hC '' labelingPolar v ⊆ solidSimplex (Fin d) := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨htQ, htv⟩ := mem_labelingPolar.1 ht
  have hmem := flagVertex_mem v hP hC
  refine mem_solidSimplex.2 ⟨fun k ↦ ?_, ?_⟩
  · rw [flagMap_apply, inner_sub_right, sub_nonneg]
    exact apply_flagVertex_le (f := (⟪t, ·⟫)) htv hP hC
      ⟨Order.monotone_of_mem_rankFlags hC (Nat.le_succ (k + 1)) (hmem k).1, (hmem k).2⟩
  · have hsum := Finset.sum_range_sub' (fun k ↦ ⟪t, flagVertex v hP hC k⟫) d
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ⟪t, flagVertex v hP hC k⟫ -
      ⟪t, flagVertex v hP hC (k + 1)⟫)] at hsum
    simp only [flagMap_apply, inner_sub_right]
    rw [hsum, ← inner_sub_right, real_inner_comm]
    exact mem_polarSet.1 htQ _
      (Set.sub_mem_sub (extremePoints_subset (hmem 0).2) (extremePoints_subset (hmem d).2))

/-- M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
arXiv:2610.09990v1, claim (ii) in the proof of Lemma 4, p. 3. For a complete flag `C` of `P`
and two different labelings `v` and `w` of the vertices of `P`, `D_v Q_v` and `D_w Q_w` have
disjoint interiors. The source takes a convex polytope `P` of full dimension `d`; that `P` is
nonempty is enough. For a smaller dimension both interiors are empty. -/
theorem disjoint_interior_image_flagMap (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) {v w : Fin n ≃ P.extremePoints ℝ} (hvw : v ≠ w) :
    Disjoint (interior (flagMap v hP hC '' labelingPolar v))
      (interior (flagMap w hP hC '' labelingPolar w)) := by
  refine Set.disjoint_left.2 fun x hxv hxw ↦ hvw ?_
  have hinj {u : Fin n ≃ P.extremePoints ℝ}
      (hu : (interior (flagMap u hP hC '' labelingPolar u)).Nonempty) :
      Function.Injective (flagMap u hP hC) :=
    LinearMap.injective_iff_surjective.2 <| LinearMap.range_eq_top.1 <|
      Submodule.eq_top_of_nonempty_interior' _ <| hu.mono <| interior_mono <|
        (Set.image_subset_range _ _).trans_eq (LinearMap.coe_range _).symm
  have hv := hinj ⟨x, hxv⟩
  have hw := hinj ⟨x, hxw⟩
  have hpre {u : Fin n ≃ P.extremePoints ℝ} (hu : Function.Injective (flagMap u hP hC))
      {t : EuclideanSpace ℝ (Fin d)}
      (ht : flagMap u hP hC t ∈ interior (flagMap u hP hC '' labelingPolar u)) :
      t ∈ interior (labelingPolar u) := by
    have h := preimage_interior_subset_interior_preimage
      (flagMap u hP hC).continuous_of_finiteDimensional ht
    rwa [Set.preimage_image_eq _ hu] at h
  obtain ⟨t, ht, rfl⟩ := interior_subset hxv
  obtain ⟨t', ht', htt'⟩ := interior_subset hxw
  obtain rfl : t = t' :=
    eq_of_flagMap_eq hv hw (mem_labelingPolar.1 ht).2 (mem_labelingPolar.1 ht').2 htt'.symm
  have hmv := strictMono_inner_of_mem_interior (hpre hv hxv)
  have hmw := strictMono_inner_of_mem_interior (hpre hw (htt' ▸ hxw))
  have hrange (u : Fin n ≃ P.extremePoints ℝ) :
      Set.range (fun i ↦ ⟪t, u i⟫) =
        Set.range fun p : P.extremePoints ℝ ↦ ⟪t, (p : EuclideanSpace ℝ (Fin d))⟫ :=
    u.surjective.range_comp fun p : P.extremePoints ℝ ↦ ⟪t, (p : EuclideanSpace ℝ (Fin d))⟫
  have heq := (hmv.range_inj_of_wellFoundedLT hmw).1 ((hrange v).trans (hrange w).symm)
  refine Equiv.ext fun i ↦ ?_
  have hi : v.symm (w i) = i := hmv.injective (by simpa using (congrFun heq i).symm)
  exact (v.symm_apply_eq.1 hi).symm

/-- M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
arXiv:2610.09990v1, formula (4) in the proof of Lemma 4, p. 3, without its last equality. For a
complete flag `C` of `P`, the volumes of the sets `D_v Q_v`, summed over all labelings `v` of the
vertices of `P`, add up to at most the volume of the simplex `Δ_d`. There are always finitely many
labelings, and the sum is taken in `ℝ≥0∞`. The source takes a convex polytope `P` of full dimension
`d`; that `P` is nonempty is enough. For a smaller dimension every term is `0`. -/
theorem sum_volume_image_flagMap_le [Fintype (Fin n ≃ P.extremePoints ℝ)] (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) :
    ∑ v : Fin n ≃ P.extremePoints ℝ, volume (flagMap v hP hC '' labelingPolar v) ≤
      volume (solidSimplex (Fin d)) := by
  have hconv (v : Fin n ≃ P.extremePoints ℝ) : Convex ℝ (flagMap v hP hC '' labelingPolar v) :=
    (convex_labelingPolar v).linear_image (flagMap v hP hC)
  have hint (v : Fin n ≃ P.extremePoints ℝ) :=
    interior_ae_eq_of_null_frontier ((hconv v).addHaar_frontier volume)
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion₀ (fun v w hvw ↦
    (disjoint_interior_image_flagMap hP hC hvw).aedisjoint.congr (hint v).symm (hint w).symm)
    fun v ↦ (hconv v).nullMeasurableSet volume]
  exact measure_mono (Set.iUnion_subset fun v ↦ image_flagMap_subset_solidSimplex hP hC v)
