module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Order.FaceLattice.Basic
import FlagsFaces.Analysis.GeomMean
import FlagsFaces.Order.Cover
import FlagsFaces.Order.FaceLattice.Flags

/-!
# The weighted step in a thin lattice

The vertices of an interval `[a, b]` are the covers `v ≤ b` of `a`, and its facets are the elements
`J ≥ a` that `b` covers.

## Main statements

* `Order.IsThinLattice.exists_bijOn_rankFlags_not_le`: the complete flags of `[a, b]` can be
  permuted so that the new vertex does not lie below the old facet.
* `Order.finsum_div_le_rk_sub_rk`: the bound for the sum of `w v / c v` over the vertices below `H`,
  in a partial order with greatest lower bounds and a strictly monotone `rk`.
  `Order.IsThinLattice.finsum_div_le_rk_sub_rk` is the case of a thin lattice, which may be
  infinite.
* `Order.IsThinLattice.geomMean_mul_flagAbundance_div_le`: Proposition C of the source, for thin
  lattices, which may be infinite.
  `Order.IsThinLattice.geomMean_mul_flagAbundance_div_le_of_pos` is the form for an arbitrary index
  `s`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Order

/-- Let the vertices `v` of `[a, b]` have weights `w v ≥ 0`, and for each vertex `v ≤ H` let `c v`
be the least `Z_J` over the facets `J` of `[a, b]` that do not contain `v`. Then the sum of
`w v / c v` over the vertices `v ≤ H` is at most `rk H - rk a`. Of the order this uses only that any
two elements have a greatest lower bound, and that `rk` is strictly monotone. The order may be
infinite: a sum with infinitely many nonzero terms, in `Z_J` too, is `0` by convention, and
`w v / c v = 0` if `c v = 0`. -/
theorem finsum_div_le_rk_sub_rk {α : Type*} [PartialOrder α] {rk : α → ℕ}
    (hrk : StrictMono rk) (hglb : ∀ x y : α, ∃ z, IsGLB {x, y} z) {a b H : α} (haH : a ≤ H)
    (hHb : H ≤ b) {w c : α → ℝ} (hw : ∀ v, a ⋖ v → v ≤ b → 0 ≤ w v)
    (hc : ∀ v, a ⋖ v → v ≤ H →
      IsLeast {Z | ∃ J, a ≤ J ∧ J ⋖ b ∧ ¬ v ≤ J ∧ Z = weightOutside a b w J} (c v)) :
    ∑ᶠ (v : α) (_ : a ⋖ v ∧ v ≤ H), w v / c v ≤ (rk H : ℝ) - rk a := by
  have := hrk.wellFoundedLT
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    have hrkaH : (0 : ℝ) ≤ rk H - rk a := sub_nonneg.2 (mod_cast hrk.monotone haH)
    suffices hmem : ∑ᶠ v ∈ {v | a ⋖ v ∧ v ≤ H}, w v / c v ≤ (rk H : ℝ) - rk a by simpa using hmem
    obtain hinf | hfin :=
      ({v | a ⋖ v ∧ v ≤ H} ∩ Function.support fun v ↦ w v / c v).finite_or_infinite.symm
    · exact (finsum_mem_eq_zero_of_infinite hinf).trans_le hrkaH
    obtain hempty | hne :=
      ({v | a ⋖ v ∧ v ≤ H} ∩ Function.support fun v ↦ w v / c v).eq_empty_or_nonempty
    · rwa [← finsum_mem_inter_support, hempty, finsum_mem_empty]
    -- A facet `J` of least `Z_J` among those that miss a vertex below `H` with `w v / c v ≠ 0`.
    obtain ⟨v₀, ⟨⟨hav₀, hv₀H⟩, hv₀⟩, hmin⟩ := Set.exists_min_image _ c hfin hne
    obtain ⟨J, haJ, hJb, hv₀J, hJ⟩ := (hc v₀ hav₀ hv₀H).1
    have hcJ {v : α} (hav : a ⋖ v) (hvH : v ≤ H) (hv : w v / c v ≠ 0) (hvJ : ¬ v ≤ J) :
        c v = weightOutside a b w J :=
      le_antisymm ((hc v hav hvH).2 ⟨J, haJ, hJb, hvJ, rfl⟩) (hJ ▸ hmin v ⟨⟨hav, hvH⟩, hv⟩)
    obtain ⟨G, hG⟩ := hglb H J
    have hGH : G ≤ H := hG.1 (by simp)
    have hGJ : G ≤ J := hG.1 (by simp)
    have hGlt : G < H := lt_of_le_of_ne hGH fun hGH ↦ hv₀J (hv₀H.trans (hGH ▸ hGJ))
    have hbelow : ∑ᶠ v ∈ {v | a ⋖ v ∧ v ≤ G}, w v / c v ≤ (rk G : ℝ) - rk a := by
      simpa using ih G hGlt (hG.2 (by simp [haH, haJ])) (hGH.trans hHb)
        fun v hav hvG ↦ hc v hav (hvG.trans hGH)
    have hinter : {v | a ⋖ v ∧ v ≤ H} ∩ Set.Iic J = {v | a ⋖ v ∧ v ≤ G} :=
      Set.ext fun v ↦ ⟨fun hv ↦ ⟨hv.1.1, hG.2 (by simp [hv.1.2, Set.mem_Iic.1 hv.2])⟩,
        fun hv ↦ ⟨⟨hv.1, hv.2.trans hGH⟩, hv.2.trans hGJ⟩⟩
    have hle_one : ∑ᶠ v ∈ {v | a ⋖ v ∧ v ≤ H} \ Set.Iic J, w v / c v ≤ 1 := by
      have hZ : weightOutside a b w J = ∑ᶠ v ∈ {v | (a ⋖ v ∧ v ≤ b) ∧ ¬ v ≤ J}, w v := by
        simp [weightOutside]
      -- The sum `Z_J` is not `0`, so it has finitely many nonzero terms.
      have hZfin : ({v | (a ⋖ v ∧ v ≤ b) ∧ ¬ v ≤ J} ∩ Function.support w).Finite := by
        by_contra hinf
        rw [finsum_mem_eq_zero_of_infinite hinf] at hZ
        exact hv₀ (by simp [hJ, hZ])
      have hDfin := hfin.subset (Set.inter_subset_inter_left
        (Function.support fun v ↦ w v / c v) (Set.sdiff_subset (t := Set.Iic J)))
      have hnonneg : ∀ v ∈ hZfin.toFinset, 0 ≤ w v := fun v hv ↦
        have hv := (hZfin.mem_toFinset.1 hv).1
        hw v hv.1.1 hv.1.2
      rw [finsum_mem_eq_sum _ hDfin]
      calc ∑ v ∈ hDfin.toFinset, w v / c v
          = (∑ v ∈ hDfin.toFinset, w v) / weightOutside a b w J := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            obtain ⟨⟨hvH, hvJ⟩, hv⟩ := hDfin.mem_toFinset.1 hv
            rw [hcJ hvH.1 hvH.2 hv hvJ]
        _ ≤ 1 := by
            rw [hZ, finsum_mem_eq_sum _ hZfin]
            refine div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_)
              fun v hv _ ↦ hnonneg v hv) (Finset.sum_nonneg hnonneg)
            obtain ⟨⟨hvH, hvJ⟩, hv⟩ := hDfin.mem_toFinset.1 hv
            exact hZfin.mem_toFinset.2
              ⟨⟨⟨hvH.1, hvH.2.trans hHb⟩, hvJ⟩, fun hw0 ↦ hv (by simp [hw0])⟩
    rw [← finsum_mem_inter_add_sdiff' (Set.Iic J) hfin, hinter]
    linarith [(mod_cast hrk hGlt : (rk G : ℝ) + 1 ≤ rk H)]

namespace IsThinLattice

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {rk : α → ℕ}

/-- The swap at the index `i + 1` strictly between the ends: it permutes the complete flags of
`[a, b]`, and it changes a flag at the index `i + 1` and nowhere else. -/
private theorem exists_bijOn_rankFlags_swap (h : IsThinLattice rk) {a b : α} {i : ℕ}
    (hi : rk a + (i + 1) < rk b) :
    ∃ τ : (ℕ → α) → ℕ → α, Set.BijOn τ (rankFlags rk a b) (rankFlags rk a b) ∧
      ∀ D ∈ rankFlags rk a b, (∀ j ≠ i + 1, τ D j = D j) ∧ τ D (i + 1) ≠ D (i + 1) := by
  have hcov {D : ℕ → α} (hD : D ∈ rankFlags rk a b) {j : ℕ} (hj : rk a + j < rk b) :=
    apply_covBy_apply_add_one_of_mem_rankFlags h.rk_strictMono hD hj
  have hex : ∀ D ∈ rankFlags rk a b, ∃ E, E ∈ rankFlags rk a b ∧
      (∀ j ≠ i + 1, E j = D j) ∧ E (i + 1) ≠ D (i + 1) := by
    intro D hD
    obtain ⟨x, ⟨hne, hx, hx'⟩, -⟩ := h.thin (hcov hD (by lia)) (hcov hD hi)
    refine ⟨Function.update D (i + 1) x, mem_rankFlags.2 ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
      fun j hj ↦ Function.update_of_ne hj _ _, by simpa using hne⟩
    · rw [Function.update_of_ne (by lia), apply_zero_of_mem_rankFlags hD]
    · obtain rfl | hji := eq_or_ne j i
      · rw [Function.update_self, Function.update_of_ne (by lia), h.rk_covBy hx,
          rk_apply_of_mem_rankFlags hD hj.le]
        exact ⟨hx.lt, rfl⟩
      obtain rfl | hji' := eq_or_ne j (i + 1)
      · rw [Function.update_self, Function.update_of_ne (by lia)]
        exact ⟨hx'.lt, ((mem_rankFlags.1 hD).2.1 _ hj).2⟩
      · rw [Function.update_of_ne hji', Function.update_of_ne (by lia)]
        exact (mem_rankFlags.1 hD).2.1 j hj
    · rw [Function.update_of_ne (by lia), apply_eq_of_mem_rankFlags hD hj]
  choose! τ hτ using hex
  have hinv : ∀ D ∈ rankFlags rk a b, τ (τ D) = D := by
    intro D hD
    obtain ⟨hE, hEj, hEi⟩ := hτ D hD
    obtain ⟨hG, hGj, hGi⟩ := hτ _ hE
    funext j
    obtain rfl | hj := eq_or_ne j (i + 1)
    · have hGl := hcov hG (j := i) (by lia)
      have hGr := hcov hG hi
      have hDl := hcov hD (j := i) (by lia)
      have hDr := hcov hD hi
      rw [hGj i (by lia)] at hGl
      rw [hGj (i + 1 + 1) (by lia)] at hGr
      rw [← hEj i (by lia)] at hDl
      rw [← hEj (i + 1 + 1) (by lia)] at hDr
      exact (h.thin (hcov hE (by lia)) (hcov hE hi)).unique ⟨hGi, hGl, hGr⟩
        ⟨hEi.symm, hDl, hDr⟩
    · rw [hGj j hj, hEj j hj]
  have hmaps : Set.MapsTo τ (rankFlags rk a b) (rankFlags rk a b) := fun D hD ↦ (hτ D hD).1
  exact ⟨τ, Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps, fun D hD ↦ (hτ D hD).2⟩

/-- Bondarenko and Poliakova, proof of Proposition C, p. 4: the swaps from facet down to vertex
permute the complete flags of `[a, b]`, and the new vertex `σ D 1` does not lie below the old facet
`D (m - 1)`, where `m = rk b - rk a`. The source has `m ≥ 2`; for `m = 1` there is nothing to swap,
and the vertex `b` does not lie below the facet `a`. The lattice may be infinite. -/
theorem exists_bijOn_rankFlags_not_le (h : IsThinLattice rk) {a b : α} (hab : rk a < rk b) :
    ∃ σ : (ℕ → α) → ℕ → α, Set.BijOn σ (rankFlags rk a b) (rankFlags rk a b) ∧
      ∀ D ∈ rankFlags rk a b, ¬ σ D 1 ≤ D (rk b - rk a - 1) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt hab
  have hpm : rk b - rk a - 1 = p := by lia
  rw [hpm]
  -- After `k` swaps, at the indices `p, ..., i`, the element at `i` is new and not below `D p`.
  have key (k : ℕ) : ∀ i, 1 ≤ i → i + k = p + 1 → ∃ σ : (ℕ → α) → ℕ → α,
      Set.BijOn σ (rankFlags rk a b) (rankFlags rk a b) ∧
        ∀ D ∈ rankFlags rk a b, (∀ j < i, σ D j = D j) ∧ ¬ σ D i ≤ D p := by
    induction k with
    | zero =>
      rintro i - rfl
      refine ⟨id, Set.bijOn_id _, fun D hD ↦ ⟨by simp, ?_⟩⟩
      rw [id_eq]
      exact (apply_lt_apply_add_one_of_mem_rankFlags hD (by lia)).not_ge
    | succ k ih =>
      intro i hi hik
      obtain ⟨σ, hσ, hσD⟩ := ih (i + 1) (by lia) (by lia)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨τ, hτ, hτD⟩ := h.exists_bijOn_rankFlags_swap (a := a) (b := b) (i := l) (by lia)
      refine ⟨fun D ↦ τ (σ D), hτ.comp hσ, fun D hD ↦ ?_⟩
      obtain ⟨hlow, hnot⟩ := hσD D hD
      obtain ⟨hsame, hne⟩ := hτD _ (hσ.mapsTo hD)
      refine ⟨fun j hj ↦ (hsame j hj.ne).trans (hlow j (by lia)), fun hle ↦ hnot ?_⟩
      have hold := apply_covBy_apply_add_one_of_mem_rankFlags h.rk_strictMono (hσ.mapsTo hD)
        (i := l + 1) (by lia)
      have hnew := apply_covBy_apply_add_one_of_mem_rankFlags h.rk_strictMono
        (hτ.mapsTo (hσ.mapsTo hD)) (i := l + 1) (by lia)
      rw [hsame (l + 1 + 1) (by lia)] at hnew
      -- The element at `l + 2` is the join of the new and the old element at `l + 1`.
      have hlub := hnew.isLUB_pair hold.le
        (fun hle' ↦ (hold.eq_or_eq hle' hnew.le).elim hne hnew.ne) (h.exists_isLUB _ _)
      have hold_le : σ D (l + 1) ≤ D p := by
        rw [hlow (l + 1) (by lia)]
        exact monotone_of_mem_rankFlags hD (by lia)
      exact hlub.2 (by simp [hle, hold_le])
  obtain ⟨σ, hσ, hσD⟩ := key p 1 le_rfl (by lia)
  exact ⟨σ, hσ, fun D hD ↦ (hσD D hD).2⟩

/-- Bondarenko and Poliakova, proof of Proposition C, p. 4: let the vertices `v` of `[a, b]` have
weights `w v ≥ 0`, and for each vertex `v ≤ H` let `c v` be the least `Z_J` over the facets `J` of
`[a, b]` that do not contain `v`. Then the sum of `w v / c v` over the vertices `v ≤ H` is at most
`rk H - rk a`. The source has `w v > 0`; if `c v = 0`, then `w v / c v = 0` by convention. The
source is on finite lattices. Here the lattice may be infinite: a sum with infinitely many nonzero
terms, in `Z_J` too, is `0` by convention. See `Order.finsum_div_le_rk_sub_rk` for a more general
form. -/
theorem finsum_div_le_rk_sub_rk (h : IsThinLattice rk) {a b H : α} (haH : a ≤ H)
    (hHb : H ≤ b) {w c : α → ℝ} (hw : ∀ v, a ⋖ v → v ≤ b → 0 ≤ w v)
    (hc : ∀ v, a ⋖ v → v ≤ H →
      IsLeast {Z | ∃ J, a ≤ J ∧ J ⋖ b ∧ ¬ v ≤ J ∧ Z = weightOutside a b w J} (c v)) :
    ∑ᶠ (v : α) (_ : a ⋖ v ∧ v ≤ H), w v / c v ≤ (rk H : ℝ) - rk a :=
  Order.finsum_div_le_rk_sub_rk h.rk_strictMono h.exists_isGLB haH hHb hw hc

/-- For each vertex `v` of a finite interval `[a, b]` there is a least `Z_J` over the facets `J` of
`[a, b]` that do not contain `v`: such facets exist, since the facets of `[a, b]` meet in `a`. -/
private theorem exists_isLeast_weightOutside (h : IsThinLattice rk) {a b v : α}
    (hfin : (Set.Icc a b).Finite) (w : α → ℝ) (hav : a ⋖ v) (hvb : v ≤ b) :
    ∃ z, IsLeast {Z | ∃ J, a ≤ J ∧ J ⋖ b ∧ ¬ v ≤ J ∧ Z = weightOutside a b w J} z := by
  have hmiss : ∃ J, a ≤ J ∧ J ⋖ b ∧ ¬ v ≤ J := by
    by_contra! hcon
    exact hav.lt.not_ge ((h.isGLB_covBy (hav.lt.trans_le hvb)).2 fun J hJ ↦ hcon J hJ.1 hJ.2)
  obtain ⟨J, ⟨haJ, hJb, hvJ⟩, hmin⟩ := Set.exists_min_image {J | a ≤ J ∧ J ⋖ b ∧ ¬ v ≤ J}
    (weightOutside a b w) (hfin.subset fun J hJ ↦ ⟨hJ.1, hJ.2.1.le⟩) hmiss
  refine ⟨_, ⟨J, haJ, hJb, hvJ, rfl⟩, ?_⟩
  rintro _ ⟨K, haK, hKb, hvK, rfl⟩
  exact hmin K ⟨haK, hKb, hvK⟩

/-- The averaging step in the proof of Proposition C, for the complete flags `D` of `[a, b]` through
a fixed `H`, if they are finitely many: if the `q v` over the vertices `v ≤ H` have sum at most
`rk H - rk a`, then `q (D 1) * (u(a, H) / u(D 1, H))` has mean at most `1`. If `H ≤ b` fails, there
are no such flags, and both sides are `0`. -/
private theorem sum_through_le_card (h : IsThinLattice rk) {a b H : α} {t : ℕ}
    {q : α → ℝ} (hH : rk H = rk a + (t + 1))
    (hsum : ∑ᶠ (v : α) (_ : a ⋖ v ∧ v ≤ H), q v ≤ (t : ℝ) + 1) {S : Finset (ℕ → α)}
    (hS : ∀ D, D ∈ S ↔ D ∈ rankFlags rk a b ∧ D (t + 1) = H) :
    ∑ D ∈ S, q (D 1) * (flagAbundance rk a H / flagAbundance rk (D 1) H) ≤ (S.card : ℝ) := by
  classical
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simp
  have hHa : rk H - rk a = t + 1 := by lia
  have hcard : S.card = (rankFlags rk a H).ncard * (rankFlags rk H b).ncard := by
    rw [← ncard_sep_rankFlags_apply_eq b hHa, ← Set.ncard_coe_finset]
    congr 1
    ext D
    simp [hS]
  -- Since `S` is finite and not empty, `[a, H]` has finitely many flags, so it is finite.
  have hfin : (rankFlags rk a H).Finite :=
    Set.finite_of_ncard_ne_zero (left_ne_zero_of_mul (hcard ▸ hne.card_ne_zero))
  have hVfin : {v | a ⋖ v ∧ v ≤ H}.Finite :=
    (h.finite_Icc_of_finite_rankFlags hfin).subset fun v hv ↦ ⟨hv.1.le, hv.2⟩
  rw [finsum_cond_eq_sum_of_cond_iff q (t := hVfin.toFinset) (by simp)] at hsum
  have hmaps : ∀ D ∈ S, D 1 ∈ hVfin.toFinset := by
    intro D hD
    obtain ⟨hD, rfl⟩ := (hS D).1 hD
    have hrk := (rk_mem_Icc_of_mem_rankFlags hD (t + 1)).2
    have hcov := apply_covBy_apply_add_one_of_mem_rankFlags h.rk_strictMono hD (i := 0) (by lia)
    rw [apply_zero_of_mem_rankFlags hD] at hcov
    exact hVfin.mem_toFinset.2 ⟨hcov, monotone_of_mem_rankFlags hD (by lia)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfibre : ∀ v ∈ hVfin.toFinset,
      ∑ D ∈ S with D 1 = v, q (D 1) * (flagAbundance rk a H / flagAbundance rk (D 1) H) =
        q v * (S.card / ((t : ℝ) + 1)) := by
    intro v hv
    replace hv := hVfin.mem_toFinset.1 hv
    have hrkv := h.rk_covBy hv.1
    have hHv : rk H - rk v = t := by lia
    have hpos : (0 : ℝ) < (rankFlags rk v H).ncard := by
      obtain ⟨C, hC⟩ := h.nonempty_rankFlags hv.1.le
      obtain ⟨D, hD⟩ := h.nonempty_rankFlags hv.2
      obtain ⟨E, hE, -⟩ := (bijOn_rankFlags_prod rk a H v).surjOn (Set.mk_mem_prod hC hD)
      have hthrough := (Set.ncard_pos (hfin.subset (Set.sep_subset _ _))).2 ⟨E, hE⟩
      rw [ncard_sep_rankFlags_apply_eq H rfl] at hthrough
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (right_ne_zero_of_mul hthrough.ne'))
    -- A flag of `[a, v]` has no choice, so a flag through `v` and `H` is given by its later parts.
    have hone : (rankFlags rk a v).ncard = 1 :=
      Set.ncard_eq_one.2 <| Set.exists_eq_singleton_iff_nonempty_subsingleton.2
        ⟨h.nonempty_rankFlags hv.1.le, fun C hC D hD ↦ funext fun i ↦ by
          cases i with
          | zero => rw [apply_zero_of_mem_rankFlags hC, apply_zero_of_mem_rankFlags hD]
          | succ i =>
            rw [apply_eq_of_mem_rankFlags hC (by lia), apply_eq_of_mem_rankFlags hD (by lia)]⟩
    have hcount : ((S.filter fun D ↦ D 1 = v).card : ℝ) =
        (rankFlags rk v H).ncard * (rankFlags rk H b).ncard := by
      have hthrough := ncard_sep_rankFlags_apply_eq_and b hHa (p := fun C ↦ C 1 = v) (by simp)
      rw [ncard_sep_rankFlags_apply_eq H (by lia), hone, one_mul] at hthrough
      rw [← Nat.cast_mul, ← hthrough, ← Set.ncard_coe_finset]
      congr 2
      ext D
      simp [hS, and_assoc]
    have hratio : flagAbundance rk a H / flagAbundance rk v H =
        (rankFlags rk a H).ncard / ((rankFlags rk v H).ncard * ((t : ℝ) + 1)) := by
      rw [flagAbundance, flagAbundance, hHa, hHv, Nat.factorial_succ]
      push_cast
      field_simp
    calc ∑ D ∈ S with D 1 = v, q (D 1) * (flagAbundance rk a H / flagAbundance rk (D 1) H)
        = (S.filter fun D ↦ D 1 = v).card *
            (q v * (flagAbundance rk a H / flagAbundance rk v H)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun D hD ↦ ?_
          rw [(Finset.mem_filter.1 hD).2]
      _ = q v * (S.card / ((t : ℝ) + 1)) := by
          rw [hcount, hratio, hcard, Nat.cast_mul]
          field_simp
  rw [Finset.sum_congr rfl hfibre, ← Finset.sum_mul]
  calc (∑ v ∈ hVfin.toFinset, q v) * (S.card / ((t : ℝ) + 1))
      ≤ ((t : ℝ) + 1) * (S.card / ((t : ℝ) + 1)) := by gcongr
    _ = S.card := by field_simp

/-- The averaging step in the proof of Proposition C, for all complete flags `D` of `[a, b]`, if
they are finitely many: if for each `H` in `[a, b]` the `q v` over the vertices `v ≤ H` have sum at
most `rk H - rk a`, then `q (D 1) * (u(a, D s) / u(D 1, D s))` has mean at most `1`. -/
private theorem finsum_rankFlags_le_ncard (h : IsThinLattice rk) {a b : α} {q : α → ℝ}
    (hfin : (rankFlags rk a b).Finite) {s : ℕ} (hs : 1 ≤ s) (hsb : rk a + s ≤ rk b)
    (hq : ∀ H, a ≤ H → H ≤ b → ∑ᶠ (v : α) (_ : a ⋖ v ∧ v ≤ H), q v ≤ (rk H : ℝ) - rk a) :
    ∑ᶠ D ∈ rankFlags rk a b,
        q (D 1) * (flagAbundance rk a (D s) / flagAbundance rk (D 1) (D s)) ≤
      (rankFlags rk a b).ncard := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
    ← Finset.sum_fiberwise_of_maps_to fun _ ↦ Finset.mem_image_of_mem fun D : ℕ → α ↦ D s,
    Finset.card_eq_sum_card_image fun D ↦ D s]
  push_cast
  refine Finset.sum_le_sum fun H hH ↦ ?_
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hH
  rw [hfin.mem_toFinset] at hD
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨haH, hHb⟩ := mem_Icc_of_mem_rankFlags hD (t + 1)
  have hrkH := rk_apply_of_mem_rankFlags hD hsb
  have hsum := hq _ haH hHb
  rw [hrkH] at hsum
  push_cast at hsum
  refine le_of_eq_of_le (Finset.sum_congr rfl fun E hE ↦ ?_)
    (h.sum_through_le_card (b := b) (q := q) hrkH (by linarith) (by simp))
  rw [(Finset.mem_filter.1 hE).2]

/-- Bondarenko and Poliakova, Proposition C (Weighted step), p. 4, for an interval `[a, b]` of rank
`m` in a thin lattice: over the complete flags `D` of `[a, b]`, with `V = D 1`, `B = D (m - 1)` and
`H = D s`, the geometric mean of `Z_B` is at least that of `w V * (u(a, H) / u(V, H))`. The source
has `m ≥ 2`; for `m = 1` both sides are `w b`. The source is on finite lattices. Here the lattice
may be infinite, but if `[a, b]` has infinitely many complete flags, the statement is trivial: both
means are `1` by convention. They are also `1` if `a ≤ b` fails, since there are then no flags. -/
theorem geomMean_mul_flagAbundance_div_le (h : IsThinLattice rk) {a b : α} {w : α → ℝ} {m s : ℕ}
    (hm : rk b = rk a + m) (hw : ∀ v, a ⋖ v → v ≤ b → 0 < w v) (hs : 1 ≤ s) (hsm : s ≤ m) :
    ((rankFlags rk a b).geomMean fun D ↦
        w (D 1) * (flagAbundance rk a (D s) / flagAbundance rk (D 1) (D s))) ≤
      (rankFlags rk a b).geomMean fun D ↦ weightOutside a b w (D (m - 1)) := by
  obtain hinf | hfin := (rankFlags rk a b).finite_or_infinite.symm
  · rw [hinf.geomMean, hinf.geomMean]
  have hIcc := h.finite_Icc_of_finite_rankFlags hfin
  have hrk : rk a < rk b := by lia
  -- The least weight `c v` outside a facet that misses the vertex `v`.
  choose! c hc using fun v (hav : a ⋖ v) (hvb : v ≤ b) ↦
    h.exists_isLeast_weightOutside hIcc w hav hvb
  have hcpos (v : α) (hav : a ⋖ v) (hvb : v ≤ b) : 0 < c v := by
    obtain ⟨J, -, -, hvJ, hJ⟩ := (hc v hav hvb).1
    rw [hJ, weightOutside]
    exact finsum_cond_pos (fun u hu ↦ (hw u hu.1.1 hu.1.2).le)
      ⟨v, ⟨⟨hav, hvb⟩, hvJ⟩, hw v hav hvb⟩ (hIcc.subset fun u hu ↦ ⟨hu.2.1.1.le, hu.2.1.2⟩)
  have hvert {D : ℕ → α} (hD : D ∈ rankFlags rk a b) : a ⋖ D 1 ∧ D 1 ≤ b := by
    have hcov := apply_covBy_apply_add_one_of_mem_rankFlags h.rk_strictMono hD (i := 0) (by lia)
    rw [apply_zero_of_mem_rankFlags hD] at hcov
    exact ⟨hcov, (mem_Icc_of_mem_rankFlags hD 1).2⟩
  obtain ⟨σ, hσ, hσD⟩ := h.exists_bijOn_rankFlags_not_le hrk
  have hm1 : rk b - rk a - 1 = m - 1 := by lia
  rw [hm1] at hσD
  have hcZ : ∀ D ∈ rankFlags rk a b, c (σ D 1) ≤ weightOutside a b w (D (m - 1)) := by
    intro D hD
    have hcov := apply_covBy_apply_add_one_of_mem_rankFlags h.rk_strictMono hD (i := m - 1)
      (by lia)
    rw [Nat.sub_add_cancel (hs.trans hsm), apply_eq_of_mem_rankFlags hD hm.le] at hcov
    exact (hc _ (hvert (hσ.mapsTo hD)).1 (hvert (hσ.mapsTo hD)).2).2
      ⟨_, (mem_Icc_of_mem_rankFlags hD (m - 1)).1, hcov, hσD D hD, rfl⟩
  calc ((rankFlags rk a b).geomMean fun D ↦
        w (D 1) * (flagAbundance rk a (D s) / flagAbundance rk (D 1) (D s)))
      ≤ (rankFlags rk a b).geomMean fun D ↦ c (D 1) := by
        refine Set.geomMean_le_geomMean_of_finsum_div_le (fun D hD ↦ mul_nonneg
          (hw _ (hvert hD).1 (hvert hD).2).le
          (div_nonneg (flagAbundance_nonneg _ _ _) (flagAbundance_nonneg _ _ _)))
          (fun D hD ↦ hcpos _ (hvert hD).1 (hvert hD).2) ?_
        exact (finsum_mem_congr rfl fun D _ ↦ mul_div_right_comm _ _ _).trans_le <|
          h.finsum_rankFlags_le_ncard (q := fun v ↦ w v / c v) hfin hs (by lia) fun H haH hHb ↦
            Order.finsum_div_le_rk_sub_rk h.rk_strictMono h.exists_isGLB haH hHb
              (fun v hav hvb ↦ (hw v hav hvb).le) fun v hav hvH ↦ hc v hav (hvH.trans hHb)
    _ = (rankFlags rk a b).geomMean fun D ↦ c (σ D 1) :=
        (hσ.geomMean_comp fun D ↦ c (D 1)).symm
    _ ≤ (rankFlags rk a b).geomMean fun D ↦ weightOutside a b w (D (m - 1)) :=
        Set.geomMean_mono (fun D hD ↦
          (hcpos _ (hvert (hσ.mapsTo hD)).1 (hvert (hσ.mapsTo hD)).2).le) hcZ

/-- Proposition C, `Order.IsThinLattice.geomMean_mul_flagAbundance_div_le`, for an arbitrary index
`s` and an interval `[a, b]` of positive rank `m`. For `s ≥ m` the element `D s` is `b`. For `s = 0`
the statement is trivial: `D 0 = a` does not lie above `D 1`, so the divisor `u(D 1, D 0)` is `0`,
and each value on the left side is `0` by the convention `x / 0 = 0`. If `a ≤ b` fails, or if
`[a, b]` has infinitely many complete flags, both means are `1` by convention. -/
theorem geomMean_mul_flagAbundance_div_le_of_pos (h : IsThinLattice rk) {a b : α}
    {w : α → ℝ} {m : ℕ} (s : ℕ) (hm : rk b = rk a + m) (hw : ∀ v, a ⋖ v → v ≤ b → 0 < w v)
    (hm0 : 0 < m) :
    ((rankFlags rk a b).geomMean fun D ↦
        w (D 1) * (flagAbundance rk a (D s) / flagAbundance rk (D 1) (D s))) ≤
      (rankFlags rk a b).geomMean fun D ↦ weightOutside a b w (D (m - 1)) := by
  obtain rfl | hs := s.eq_zero_or_pos
  · have hzero (D : ℕ → α) (hD : D ∈ rankFlags rk a b) :
        w (D 1) * (flagAbundance rk a (D 0) / flagAbundance rk (D 1) (D 0)) = 0 := by
      rw [flagAbundance_eq_zero_of_not_le rk
        (apply_lt_apply_add_one_of_mem_rankFlags hD (by lia)).not_ge, div_zero, mul_zero]
    refine Set.geomMean_mono (fun D hD ↦ (hzero D hD).ge) fun D hD ↦ (hzero D hD).trans_le ?_
    rw [weightOutside]
    exact finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ (hw v hv.1.1 hv.1.2).le
  · refine (Set.geomMean_congr fun D hD ↦ ?_).trans_le
      (h.geomMean_mul_flagAbundance_div_le hm hw (s := min s m) (by lia) (by lia))
    have hDs : D s = D (min s m) := by
      obtain hsm | hsm := le_total s m
      · rw [min_eq_left hsm]
      · rw [min_eq_right hsm, apply_eq_of_mem_rankFlags hD (i := s) (by lia),
          apply_eq_of_mem_rankFlags hD hm.le]
    rw [hDs]

end IsThinLattice

end Order
