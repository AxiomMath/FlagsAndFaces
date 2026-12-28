module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Order.FaceLattice.Basic
import FlagsFaces.Algebra.BigOperators.Finprod
import FlagsFaces.Analysis.GeomMean
import FlagsFaces.Order.FaceLattice.Flags
import FlagsFaces.Order.FaceLattice.Marking
import FlagsFaces.Order.FaceLattice.WeightedStep
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Branching: many outputs of a marking in a thin lattice

The statements of this file bound the mean number `Order.meanOutputs rk M` of outputs of a marking
`M` from below. Finiteness of the order is assumed only where it is said: over infinitely many
complete flags every geometric mean is `1` by convention.

## Main statements

* `Order.IsThinLattice.meanAbundance_div_add_one_mul_meanOutputs_le`: the effect of moving one mark
  down.
* `Order.IsThinLattice.meanOutputs_Icc_one`: if the marks are the first steps, there is one output.
* `Order.IsThinLattice.meanAbundance_mul_le_meanOutputs`: Proposition B of the source, for thin
  lattices of rank `4 * k`, finite or not.
* `Order.IsThinLattice.meanAbundance_mul_le_meanOutputs_of_card_eq`: the same bound for a thin
  lattice of any rank, finite or not, and any `k + l` marks after step `k`, where `l ≤ k`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Order

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {rk : α → ℕ}

namespace IsThinLattice

/-! ### The outputs of a marking and the first mark after a step -/

/-- If the first `p` steps are marked and the next mark is at `n + 1`, then the number of outputs
is `Z_B` for the facet `B = C n` of `[C p, C (n + 1)]`, where a vertex `v` has as its weight the
number of outputs from `v` on. -/
private theorem ncard_markingOutputs_eq_weightOutside [Finite α] (h : IsThinLattice rk) {C : ℕ → α}
    (hC : C ∈ rankFlags rk ⊥ ⊤) {M : Finset ℕ} {p n : ℕ} (hpn : p ≤ n) (hn : n < rk ⊤)
    (hM : Finset.Icc 1 p ⊆ M) (hnM : n + 1 ∈ M) (hnext : ∀ j, p < j → j ≤ n → j ∉ M) :
    ((markingOutputs rk C M).ncard : ℝ) =
      weightOutside (C p) (C (n + 1))
        (fun v ↦ ((markingOutputsFrom rk C M (n + 1) v).ncard : ℝ)) (C n) := by
  have hmono := monotone_of_mem_rankFlags hC
  have hout : markingOutputs rk C M =
      ⋃ v ∈ {v | (C p ⋖ v ∧ v ≤ C (n + 1)) ∧ ¬ v ≤ C n}, markingOutputsFrom rk C M (n + 1) v := by
    rw [markingOutputs_eq_markingOutputsFrom h.rk_bot h.rk_strictMono hC (hpn.trans hn.le) hM,
      markingOutputsFrom_eq_of_notMem hpn hn.le hnext]
    ext z
    simp [mem_markingOutputsFrom_iff hn, hnM, and_comm, and_left_comm, and_assoc]
  have hdisj : {v | (C p ⋖ v ∧ v ≤ C (n + 1)) ∧ ¬ v ≤ C n}.PairwiseDisjoint
      (markingOutputsFrom rk C M (n + 1)) := fun v hv v' hv' hne ↦
    Set.disjoint_left.2 fun z hz hz' ↦ hne <|
      (isGLB_of_mem_markingOutputsFrom h.exists_isGLB hmono hn hv.1.2 hz).unique
        (isGLB_of_mem_markingOutputsFrom h.exists_isGLB hmono hn hv'.1.2 hz')
  rw [hout, (Set.toFinite _).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
    Nat.cast_finsum_mem (Set.toFinite _)]
  simp [weightOutside]

/-- If the first `p` steps are marked and the next mark is moved from `i` to `p + 1`, then the
outputs are those from the vertex `C (p + 1)` on after step `i`. -/
private theorem markingOutputs_insert_erase (h : IsThinLattice rk) {C : ℕ → α}
    (hC : C ∈ rankFlags rk ⊥ ⊤) {M : Finset ℕ} {p i : ℕ} (hpi : p < i) (hi : i ≤ rk ⊤)
    (hM : Finset.Icc 1 p ⊆ M) (hnext : ∀ j, p < j → j < i → j ∉ M) :
    markingOutputs rk C (insert (p + 1) (M.erase i)) =
      markingOutputsFrom rk C M i (C (p + 1)) := by
  rw [markingOutputs_eq_markingOutputsFrom h.rk_bot h.rk_strictMono hC (p := p + 1) (by lia),
    markingOutputsFrom_eq_of_notMem hpi hi]
  · refine markingOutputsFrom_congr (fun _ _ ↦ rfl) (fun j hj ↦ ?_) _
    simp [show j ≠ p + 1 by lia, hj.ne']
  · intro j hj hji
    have hjM := hnext j (by lia)
    grind
  · intro j hj
    have hjM : j ≤ p → j ∈ M := fun hjp ↦
      hM (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, hjp⟩)
    grind

/-! ### Moving a mark -/

/-- The step of `meanAbundance_div_add_one_mul_meanOutputs_le` over the complete flags that agree
with a sequence `C₀` up to index `p` and from index `n + 1` on: there it is the weighted step in
`[C₀ p, C₀ (n + 1)]`. If there is no such flag, then both products are `1`. Otherwise, for `q ≤ p`,
the divisor is `0`, and the left side is `0` by the convention `x / 0 = 0`. -/
private theorem finprod_flagAbundance_div_mul_ncard_le [Finite α] (h : IsThinLattice rk)
    {C₀ : ℕ → α} {M : Finset ℕ} {p q n : ℕ} (hqn : q ≤ n) (hn : n < rk ⊤)
    (hM : Finset.Icc 1 p ⊆ M) (hnM : n + 1 ∈ M) (hnext : ∀ j, p < j → j ≤ n → j ∉ M) :
    ∏ᶠ C ∈ {C | C ∈ rankFlags rk ⊥ ⊤ ∧ ∀ j, j ≤ p ∨ n + 1 ≤ j → C j = C₀ j},
        flagAbundance rk (C p) (C q) / flagAbundance rk (C (p + 1)) (C q) *
          ((markingOutputs rk C (insert (p + 1) (M.erase (n + 1)))).ncard : ℝ) ≤
      ∏ᶠ C ∈ {C | C ∈ rankFlags rk ⊥ ⊤ ∧ ∀ j, j ≤ p ∨ n + 1 ≤ j → C j = C₀ j},
        ((markingOutputs rk C M).ncard : ℝ) := by
  wlog hC₀ : C₀ ∈ rankFlags rk ⊥ ⊤ generalizing C₀
  · obtain hS | ⟨C₁, hC₁, hagree⟩ :=
      {C | C ∈ rankFlags rk ⊥ ⊤ ∧ ∀ j, j ≤ p ∨ n + 1 ≤ j → C j = C₀ j}.eq_empty_or_nonempty
    · rw [hS, finprod_mem_empty, finprod_mem_empty]
    · have hiff (C : ℕ → α) : (∀ j, j ≤ p ∨ n + 1 ≤ j → C j = C₀ j) ↔
          ∀ j, j ≤ p ∨ n + 1 ≤ j → C j = C₁ j :=
        forall₂_congr fun j hj ↦ by rw [hagree j hj]
      simp only [hiff]
      exact this hC₁
  have hbot := h.rk_bot
  obtain hqp | hpq := le_or_gt q p
  · have hlt : C₀ q < C₀ (p + 1) :=
      (apply_lt_apply_add_one_of_mem_rankFlags hC₀ (by lia)).trans_le
        (monotone_of_mem_rankFlags hC₀ (Nat.succ_le_succ hqp))
    rw [finprod_mem_eq_finite_toFinset_prod _
        ((finite_rankFlags rk ⊥ ⊤).subset (Set.sep_subset _ _)),
      Finset.prod_eq_zero (i := C₀) (by simp [hC₀])
        (by rw [flagAbundance_eq_zero_of_not_le rk hlt.not_ge, div_zero, zero_mul])]
    exact finprod_cond_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set w : α → ℝ := fun v ↦ ((markingOutputsFrom rk C₀ M (n + 1) v).ncard : ℝ) with hw
  have hw₀ (v : α) : 0 ≤ w v := Nat.cast_nonneg _
  have hbij := bijOn_rankFlags_splice hC₀ (p := p) (i := n + 1) (by lia)
  have hcompl {C : ℕ → α} (hC : ∀ j, j ≤ p ∨ n + 1 ≤ j → C j = C₀ j) (v : α) :
      markingOutputsFrom rk C M (n + 1) v = markingOutputsFrom rk C₀ M (n + 1) v :=
    markingOutputsFrom_congr (fun j hj ↦ hC j (Or.inr hj)) (fun _ _ ↦ Iff.rfl) v
  have hleft : ∏ᶠ D ∈ rankFlags rk (C₀ p) (C₀ (n + 1)), w (D 1) *
      (flagAbundance rk (C₀ p) (D (q - p)) / flagAbundance rk (D 1) (D (q - p))) = _ :=
    finprod_mem_eq_of_bijOn (g := fun C ↦
      flagAbundance rk (C p) (C q) / flagAbundance rk (C (p + 1)) (C q) *
        ((markingOutputs rk C (insert (p + 1) (M.erase (n + 1)))).ncard : ℝ)) _ hbij
      fun D hD ↦ by
        obtain ⟨hS, hSC⟩ := hbij.mapsTo hD
        rw [h.markingOutputs_insert_erase hS (by lia) hn hM fun j hj hjn ↦
          hnext j hj (by lia), hcompl hSC]
        simp [hw, hpq, show p < n by lia, show q < n + 1 by lia, mul_comm]
  have hright : ∏ᶠ D ∈ rankFlags rk (C₀ p) (C₀ (n + 1)),
      weightOutside (C₀ p) (C₀ (n + 1)) w (D (n + 1 - p - 1)) = _ :=
    finprod_mem_eq_of_bijOn (g := fun C ↦ ((markingOutputs rk C M).ncard : ℝ)) _ hbij
      fun D hD ↦ by
        obtain ⟨hS, hSC⟩ := hbij.mapsTo hD
        rw [h.ncard_markingOutputs_eq_weightOutside hS (by lia) hn hM hnM hnext]
        simp only [hcompl hSC]
        simp [hw, show p < n by lia, show n + 1 - p - 1 = n - p by lia]
  rw [← hleft, ← hright, ← Set.geomMean_le_geomMean_iff (finite_rankFlags rk _ _)
    (fun D _ ↦ mul_nonneg (hw₀ _)
      (div_nonneg (flagAbundance_nonneg _ _ _) (flagAbundance_nonneg _ _ _)))
    fun D _ ↦ by
      rw [weightOutside]
      exact finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ hw₀ v]
  refine h.geomMean_mul_flagAbundance_div_le ?_ (fun v _ hv ↦ ?_) (by lia) (by lia)
  · rw [rk_apply_of_mem_rankFlags hC₀ (by lia), rk_apply_of_mem_rankFlags hC₀ (by lia)]
    lia
  · exact Nat.cast_pos.2 (h.nonempty_markingOutputsFrom hC₀ M hv).ncard_pos

/-- Bondarenko and Poliakova, proof of Proposition B, p. 4: let the first `t` steps be marked in `M`
and let the next mark be at `i > q`. If `M'` is `M` with this mark moved to `t + 1`, then
`n(M) ≥ (F_{t,q} / F_{t+1,q}) n(M')`. The index `t` is `t - 1` in the source, which takes
`t + 1 ≤ q`; for `q ≤ t` and finitely many complete flags the divisor `F_{t+1,q}` is `0`, and the
left side is `0` by the convention `x / 0 = 0`. The order may be infinite; over infinitely many
complete flags every geometric mean is `1` by convention, and the statement says `1 ≤ 1`. -/
theorem meanAbundance_div_add_one_mul_meanOutputs_le (h : IsThinLattice rk)
    {M : Finset ℕ} {t q i : ℕ} (hqi : q < i) (hi : i ≤ rk ⊤) (hM : Finset.Icc 1 t ⊆ M)
    (hiM : i ∈ M) (hnext : ∀ j ∈ M, j ≤ t ∨ i ≤ j) :
    meanAbundance rk t q / meanAbundance rk (t + 1) q *
        meanOutputs rk (insert (t + 1) (M.erase i)) ≤ meanOutputs rk M := by
  obtain hfin | hinf := (rankFlags rk (⊥ : α) ⊤).finite_or_infinite
  swap
  · simp [meanAbundance, meanOutputs, hinf.geomMean]
  have hα := h.finite_of_finite_rankFlags hfin
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hqi)
  have hu (i j : ℕ) (C : ℕ → α) : 0 ≤ flagAbundance rk (C i) (C j) := flagAbundance_nonneg _ _ _
  have hquot (C : ℕ → α) := div_nonneg (hu t q C) (hu (t + 1) q C)
  rw [meanAbundance, meanAbundance, meanOutputs, meanOutputs,
    ← Set.geomMean_div fun C _ ↦ hu (t + 1) q C, ← Set.geomMean_mul fun _ _ ↦ Nat.cast_nonneg _,
    Set.geomMean_le_geomMean_iff hfin (fun C _ ↦ mul_nonneg (hquot C) (Nat.cast_nonneg _))
      fun _ _ ↦ Nat.cast_nonneg _]
  refine finprod_mem_le_finprod_mem_of_fiber hfin (fun C (j : {j // j ≤ t ∨ n + 1 ≤ j}) ↦ C j)
    (fun C _ ↦ mul_nonneg (hquot C) (Nat.cast_nonneg _)) fun C₀ _ ↦ ?_
  simp only [funext_iff, Subtype.forall]
  refine h.finprod_flagAbundance_div_mul_ncard_le (by lia) hi hM hiM fun j hj hjn hjM ↦ ?_
  have hj' := hnext j hjM
  lia

/-! ### Proposition B -/

/-- Bondarenko and Poliakova, proof of Proposition B, p. 4: when the marks are the first `j` steps,
each complete flag has exactly one output, so the mean number of outputs is `1`. For `j > rk ⊤` the
marks after `rk ⊤` have no effect. The order may be infinite; over infinitely many flags every
geometric mean is `1` by convention. -/
theorem meanOutputs_Icc_one (h : IsThinLattice rk) (j : ℕ) :
    meanOutputs rk (Finset.Icc 1 j) = 1 := by
  have hone : ∀ C ∈ rankFlags rk (⊥ : α) ⊤,
      ((markingOutputs rk C (Finset.Icc 1 j)).ncard : ℝ) = 1 := by
    intro C hC
    rw [markingOutputs_eq_markingOutputsFrom h.rk_bot h.rk_strictMono hC (min_le_right j _)
        (Finset.Icc_subset_Icc_right (min_le_left j _)),
      markingOutputsFrom_eq_of_notMem (min_le_right j _) le_rfl, markingOutputsFrom_rk_top,
      Set.ncard_singleton, Nat.cast_one]
    intro i hi hir hij
    have hij' := (Finset.mem_Icc.1 hij).2
    lia
  rw [meanOutputs, Set.geomMean_congr hone]
  simp [Set.geomMean]

/-- The bound of Proposition B when the first `t` marks already are at the steps `1, ..., t` and
the other `n` marks, `t + n = k + l`, are still at steps after `k + t`. -/
private theorem le_meanOutputs_union (h : IsThinLattice rk) {k l : ℕ} (hlk : l ≤ k)
    (n : ℕ) {t : ℕ} {R : Finset ℕ} (htn : t + n = k + l) (hR : R ⊆ Finset.Icc (k + t + 1) (rk ⊤))
    (hcard : R.card = n) :
    (k ≤ t → meanAbundance rk t (k + l) ≤ meanOutputs rk (Finset.Icc 1 t ∪ R)) ∧
      (t < k → meanAbundance rk t k * meanAbundance rk k (k + l) ≤
        meanOutputs rk (Finset.Icc 1 t ∪ R)) := by
  induction n generalizing t R with
  | zero =>
    obtain rfl : t = k + l := htn
    rw [Finset.card_eq_zero.1 hcard, Finset.union_empty, h.meanOutputs_Icc_one,
      meanAbundance_self]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ by lia⟩
  | succ n ih =>
    have hRne : R.Nonempty := Finset.card_pos.1 (by lia)
    obtain ⟨i, hiR, hmin⟩ : ∃ i ∈ R, ∀ j ∈ R, i ≤ j :=
      ⟨R.min' hRne, R.min'_mem hRne, fun j hj ↦ R.min'_le j hj⟩
    have hi := Finset.mem_Icc.1 (hR hiR)
    have hmoved : insert (t + 1) ((Finset.Icc 1 t ∪ R).erase i) =
        Finset.Icc 1 (t + 1) ∪ R.erase i := by
      grind
    obtain ⟨hlarge, hsmall⟩ := ih (t := t + 1) (R := R.erase i) (by lia)
      (fun j hj ↦ by
        obtain ⟨hji, hjR⟩ := Finset.mem_erase.1 hj
        have hij := hmin j hjR
        have hj' := Finset.mem_Icc.1 (hR hjR)
        exact Finset.mem_Icc.2 (by lia))
      (by rw [Finset.card_erase_of_mem hiR]; lia)
    have hstep {q : ℕ} {c : ℝ} (htq : t + 1 ≤ q) (hqi : q < i)
        (hc : meanAbundance rk (t + 1) q * c ≤
          meanOutputs rk (Finset.Icc 1 (t + 1) ∪ R.erase i)) :
        meanAbundance rk t q * c ≤ meanOutputs rk (Finset.Icc 1 t ∪ R) := by
      have hpos := meanAbundance_pos rk htq
      have hmove := h.meanAbundance_div_add_one_mul_meanOutputs_le (M := Finset.Icc 1 t ∪ R)
        (t := t) hqi hi.2 (by simp) (by simp [hiR]) (by grind)
      rw [hmoved] at hmove
      calc meanAbundance rk t q * c
          = meanAbundance rk t q / meanAbundance rk (t + 1) q *
              (meanAbundance rk (t + 1) q * c) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hc
              (div_nonneg (meanAbundance_nonneg rk _ _) hpos.le)
        _ ≤ _ := hmove
    refine ⟨fun hkt ↦ ?_, fun htk ↦ hstep htk (by lia) ?_⟩
    · simpa using hstep (q := k + l) (c := 1) (by lia) (by lia)
        (by simpa using hlarge (by lia))
    · obtain hlt | rfl := (Nat.succ_le_of_lt htk).lt_or_eq
      · exact hsmall hlt
      · simpa using hlarge le_rfl

/-- The bound of Proposition B for a thin lattice of any rank: if `M` consists of any `k + l` of the
steps after step `k`, where `l ≤ k`, then `n(M) ≥ F_{0,k} F_{k,k+l}`. The order may be infinite;
over infinitely many complete flags every geometric mean is `1` by convention, and the statement
says `1 ≤ 1`. -/
theorem meanAbundance_mul_le_meanOutputs_of_card_eq (h : IsThinLattice rk) {k l : ℕ}
    (hlk : l ≤ k) {M : Finset ℕ} (hM : M ⊆ Finset.Icc (k + 1) (rk ⊤)) (hcard : M.card = k + l) :
    meanAbundance rk 0 k * meanAbundance rk k (k + l) ≤ meanOutputs rk M := by
  obtain ⟨hzero, hpos⟩ := h.le_meanOutputs_union hlk (k + l) (t := 0) (by lia) hM hcard
  obtain rfl | hk := k.eq_zero_or_pos
  · simpa using hzero le_rfl
  · simpa using hpos hk

/-- Bondarenko and Poliakova, Proposition B (Branching), p. 3, for a thin lattice of rank `4 * k`:
if `M` consists of any `2 * k` of the last `3 * k` steps, then `n(M) ≥ F_{0,k} F_{k,2k}`. The source
is about finite lattices. Here the order may be infinite; over infinitely many complete flags every
geometric mean is `1` by the convention of `Set.geomMean`, and the bound reads `1 ≤ 1`. -/
theorem meanAbundance_mul_le_meanOutputs (h : IsThinLattice rk) {k : ℕ}
    (hrk : rk ⊤ = 4 * k) {M : Finset ℕ} (hM : M ⊆ Finset.Icc (k + 1) (4 * k))
    (hcard : M.card = 2 * k) :
    meanAbundance rk 0 k * meanAbundance rk k (2 * k) ≤ meanOutputs rk M := by
  rw [two_mul] at hcard ⊢
  exact h.meanAbundance_mul_le_meanOutputs_of_card_eq le_rfl (hrk ▸ hM) hcard

end IsThinLattice

end Order
