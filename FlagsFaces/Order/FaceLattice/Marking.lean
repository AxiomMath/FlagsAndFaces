module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Order.FaceLattice.Basic
import FlagsFaces.Order.Cover
import FlagsFaces.Order.FaceLattice.Flags
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Marking a flag of a thin lattice

This file concerns the outputs `Order.markingOutputs rk C M` of a marking `M` on a complete flag
`C` of a thin lattice, such as the face lattice of a polytope. For proofs by induction on the steps
it also treats the construction that starts with a given element after a given step. That a step can
be undone, and that different markings have different outputs, needs only that any two elements have
a greatest lower bound; these facts are stated for any monotone sequence `C` in such an order.

## Main definitions

* `Order.markingOutputsFrom rk C M p x`: the outputs of the marking `M` on `C` when the construction
  starts with `x` after step `p`.

## Main statements

* `Order.IsThinLattice.isGLB_marking_step`: each step of a marking can be undone by a meet.
* `Order.IsThinLattice.nonempty_markingOutputs`: every marking has an output.
* `Order.IsThinLattice.disjoint_markingOutputs`: different markings have disjoint sets of outputs.
* `Order.isGLB_marking_step_of_monotone`, `Order.disjoint_markingOutputs_of_monotone`: a step can be
  undone, and different markings have disjoint sets of outputs, for a monotone sequence in an order
  in which any two elements have a meet.
* `Order.isGLB_of_mem_markingOutputsFrom`: in such an order the element after step `p` is the meet
  of the output with `C p`.
* `Order.sum_ncard_markingOutputs_le_card`, `Order.sum_ncard_markingOutputs_le`: if such an order is
  finite, the numbers of outputs of different markings of one sequence add up to at most the number
  of elements.
* `Order.markingOutputs_eq_markingOutputsFrom`: if the first `p` steps are marked, the construction
  follows the flag up to step `p`.
* `Order.IsThinLattice.two_pow_le_card`, `Order.IsThinLattice.two_pow_sub_one_le_ncard`: a finite
  thin lattice of rank `r` has at least `2 ^ r` elements, so at least `2 ^ r - 1` other than `⊥`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Order

/-! ### The construction from a given step on -/

section OrderTop

variable {α : Type*} [PartialOrder α] [OrderTop α] {rk : α → ℕ} {C : ℕ → α} {M : Finset ℕ} {p : ℕ}

/-- The outputs of the marking `M` on the flag `C` when the construction starts with `x` after
step `p`: the possible last elements of the sequences that follow the rules of
`Order.markingOutputs` at the steps after `p`. It is used for `p ≤ rk ⊤` only: for `p > rk ⊤` every
element is an output, since `X p = x` then says nothing on `X (rk ⊤)`. -/
def markingOutputsFrom (rk : α → ℕ) (C : ℕ → α) (M : Finset ℕ) (p : ℕ) (x : α) : Set α :=
  {z | ∃ X : ℕ → α, X p = x ∧ X (rk ⊤) = z ∧ ∀ i, p ≤ i → i < rk ⊤ →
    (i + 1 ∉ M → X (i + 1) = X i) ∧
    (i + 1 ∈ M → X i ⋖ X (i + 1) ∧ X (i + 1) ≤ C (i + 1) ∧ ¬ X (i + 1) ≤ C i)}

/-- The outputs from step `p` on depend only on the flag from `p` on and on the marks after `p`. -/
theorem markingOutputsFrom_congr {C' : ℕ → α} {M' : Finset ℕ} (hC : ∀ i, p ≤ i → C i = C' i)
    (hM : ∀ i, p < i → (i ∈ M ↔ i ∈ M')) (x : α) :
    markingOutputsFrom rk C M p x = markingOutputsFrom rk C' M' p x := by
  ext z
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [hC i hi, hC (i + 1) (by lia), hM (i + 1) (by lia)]

/-- The outputs from step `p` on, by the choice `y` made at step `p + 1`. -/
theorem mem_markingOutputsFrom_iff (hp : p < rk ⊤) {x z : α} :
    z ∈ markingOutputsFrom rk C M p x ↔ ∃ y, z ∈ markingOutputsFrom rk C M (p + 1) y ∧
      (p + 1 ∉ M → y = x) ∧ (p + 1 ∈ M → x ⋖ y ∧ y ≤ C (p + 1) ∧ ¬ y ≤ C p) := by
  constructor
  · rintro ⟨X, rfl, hz, hX⟩
    exact ⟨X (p + 1), ⟨X, rfl, hz, fun i hi ↦ hX i (by lia)⟩, hX p le_rfl hp⟩
  · rintro ⟨y, ⟨X, rfl, hz, hX⟩, hy⟩
    refine ⟨Function.update X p x, by simp, by simpa [hp.ne'] using hz, fun i hi hir ↦ ?_⟩
    obtain rfl | hlt := hi.eq_or_lt
    · simpa using hy
    · simpa [hlt.ne', show i + 1 ≠ p by lia] using hX i hlt hir

/-- After the last step nothing is left to choose. -/
@[simp]
theorem markingOutputsFrom_rk_top (C : ℕ → α) (M : Finset ℕ) (x : α) :
    markingOutputsFrom rk C M (rk ⊤) x = {x} := by
  ext z
  constructor
  · rintro ⟨X, rfl, rfl, -⟩
    simp
  · rintro rfl
    exact ⟨fun _ ↦ z, rfl, rfl, fun i hi hi' ↦ absurd hi' hi.not_gt⟩

/-- Steps without a mark change nothing. -/
theorem markingOutputsFrom_eq_of_notMem {p' : ℕ} (hpp' : p ≤ p') (hp' : p' ≤ rk ⊤)
    (hM : ∀ j, p < j → j ≤ p' → j ∉ M) (x : α) :
    markingOutputsFrom rk C M p x = markingOutputsFrom rk C M p' x := by
  induction p', hpp' using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hnM : n + 1 ∉ M := hM (n + 1) (by lia) le_rfl
    rw [ih (by lia) fun j hj hjn ↦ hM j hj (by lia)]
    ext z
    simp [mem_markingOutputsFrom_iff hp', hnM]

end OrderTop

variable {α : Type*} [PartialOrder α]

/-- The marks are the steps at which the sequence `X` of a marking changes. -/
private theorem mem_iff_ne_of_marking_step {C X : ℕ → α} {M : Finset ℕ} {i : ℕ}
    (hX : (i + 1 ∉ M → X (i + 1) = X i) ∧
      (i + 1 ∈ M → X i ⋖ X (i + 1) ∧ X (i + 1) ≤ C (i + 1) ∧ ¬ X (i + 1) ≤ C i)) :
    i + 1 ∈ M ↔ X (i + 1) ≠ X i :=
  ⟨fun hm ↦ (hX.2 hm).1.lt.ne', fun hne ↦ by_contra fun hm ↦ hne (hX.1 hm)⟩

/-- One step of a marking, from `x ≤ c` to `y`, with a mark if `m` holds: if any two elements have a
meet, then `x` is the meet of `y` and `c`. -/
private theorem isGLB_of_step (hinf : ∀ a b : α, ∃ c, IsGLB {a, b} c) {x y c c' : α} {m : Prop}
    (hxc : x ≤ c) (hstep : (¬ m → y = x) ∧ (m → x ⋖ y ∧ y ≤ c' ∧ ¬ y ≤ c)) :
    IsGLB {y, c} x := by
  by_cases hm : m
  · obtain ⟨hcov, -, hnot⟩ := hstep.2 hm
    exact hcov.isGLB_pair hxc hnot (hinf y c)
  · rw [hstep.1 hm]
    exact ⟨by simp [hxc], fun v hv ↦ hv (by simp)⟩

variable [BoundedOrder α] {rk : α → ℕ} {C : ℕ → α} {M : Finset ℕ}

/-- The outputs of a marking are those of the construction that starts with `⊥` after step `0`. -/
@[simp]
theorem markingOutputsFrom_zero_bot (C : ℕ → α) (M : Finset ℕ) :
    markingOutputsFrom rk C M 0 ⊥ = markingOutputs rk C M := by
  simp [markingOutputs, markingOutputsFrom]

/-- The elements `X i` of a marking of the flag `C` stay below the elements `C i` of the flag. -/
private theorem marking_le (hC : Monotone C) {X : ℕ → α} (hX₀ : X 0 = ⊥)
    (hX : ∀ i < rk ⊤, (i + 1 ∉ M → X (i + 1) = X i) ∧
      (i + 1 ∈ M → X i ⋖ X (i + 1) ∧ X (i + 1) ≤ C (i + 1) ∧ ¬ X (i + 1) ≤ C i))
    {i : ℕ} (hi : i ≤ rk ⊤) : X i ≤ C i := by
  induction i with
  | zero => exact hX₀.trans_le bot_le
  | succ i ih =>
    by_cases hm : i + 1 ∈ M
    · exact ((hX i hi).2 hm).2.1
    · exact ((hX i hi).1 hm).trans_le ((ih (Nat.le_of_succ_le hi)).trans (hC i.le_succ))

/-! ### Undoing a step -/

/-- If any two elements have a meet, then at every step of a marking of a monotone sequence `C` the
element before the step is the meet of the element after it with `C i`. For a complete flag of a
thin lattice this is `Order.IsThinLattice.isGLB_marking_step`. -/
theorem isGLB_marking_step_of_monotone (hinf : ∀ a b : α, ∃ c, IsGLB {a, b} c) (hC : Monotone C)
    {X : ℕ → α} (hX₀ : X 0 = ⊥)
    (hX : ∀ i < rk ⊤, (i + 1 ∉ M → X (i + 1) = X i) ∧
      (i + 1 ∈ M → X i ⋖ X (i + 1) ∧ X (i + 1) ≤ C (i + 1) ∧ ¬ X (i + 1) ≤ C i))
    {i : ℕ} (hi : i < rk ⊤) : IsGLB {X (i + 1), C i} (X i) :=
  isGLB_of_step hinf (marking_le hC hX₀ hX hi.le) (hX i hi)

omit [BoundedOrder α] in
/-- If any two elements have a meet, then the element `x` from which the construction goes on after
step `p` is recovered from the output `z` as the meet of `z` and `C p`. -/
theorem isGLB_of_mem_markingOutputsFrom [OrderTop α] (hinf : ∀ a b : α, ∃ c, IsGLB {a, b} c)
    (hC : Monotone C) {p : ℕ} (hp : p ≤ rk ⊤) {x z : α} (hx : x ≤ C p)
    (hz : z ∈ markingOutputsFrom rk C M p x) :
    IsGLB {z, C p} x := by
  induction hp using Nat.decreasingInduction generalizing x with
  | self =>
    rw [markingOutputsFrom_rk_top, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by simp [hx], fun c hc ↦ hc (by simp)⟩
  | of_succ p hp ih =>
    have hCp := hC p.le_succ
    obtain ⟨y, hy, hstep⟩ := (mem_markingOutputsFrom_iff hp).1 hz
    have hxy := isGLB_of_step hinf hx hstep
    have hyC : y ≤ C (p + 1) := by
      by_cases hpM : p + 1 ∈ M
      · exact (hstep.2 hpM).2.1
      · exact (hstep.1 hpM).trans_le (hx.trans hCp)
    have hyz := ih hyC hy
    refine ⟨by simp [hx, (hxy.1 (Set.mem_insert y _)).trans (hyz.1 (Set.mem_insert z _))],
      fun c hc ↦ ?_⟩
    have hcz : c ≤ z := hc (by simp)
    have hcC : c ≤ C p := hc (by simp)
    have hcy : c ≤ y := hyz.2 (by simp [hcz, hcC.trans hCp])
    exact hxy.2 (by simp [hcC, hcy])

/-- If the first `p` steps are marked, then the construction follows the flag up to step `p`. This
holds for every strictly monotone rank function that starts at `0`. -/
theorem markingOutputs_eq_markingOutputsFrom (hbot : rk ⊥ = 0) (hrk : StrictMono rk)
    (hC : C ∈ rankFlags rk ⊥ ⊤) {p : ℕ} (hp : p ≤ rk ⊤) (hM : Finset.Icc 1 p ⊆ M) :
    markingOutputs rk C M = markingOutputsFrom rk C M p (C p) := by
  induction p with
  | zero => rw [apply_zero_of_mem_rankFlags hC, markingOutputsFrom_zero_bot]
  | succ p ih =>
    have hpM : p + 1 ∈ M := hM (by simp)
    have hcov := apply_covBy_apply_add_one_of_mem_rankFlags hrk hC (by simpa [hbot] using hp)
    rw [ih (by lia) ((Finset.Icc_subset_Icc_right p.le_succ).trans hM)]
    ext z
    rw [mem_markingOutputsFrom_iff hp]
    constructor
    · rintro ⟨y, hy, -, hmove⟩
      obtain ⟨hlt, hle, hnle⟩ := hmove hpM
      obtain heq | rfl := hcov.eq_or_eq hlt.le hle
      · exact absurd heq.le hnle
      · exact hy
    · exact fun hz ↦ ⟨_, hz, fun hn ↦ absurd hpM hn, fun _ ↦ ⟨hcov, le_rfl, hcov.lt.not_ge⟩⟩

/-! ### Disjointness of outputs, and their numbers -/

/-- If any two elements have a meet, then different markings of one monotone sequence give disjoint
sets of outputs. For a complete flag of a thin lattice this is
`Order.IsThinLattice.disjoint_markingOutputs`. -/
theorem disjoint_markingOutputs_of_monotone (hinf : ∀ a b : α, ∃ c, IsGLB {a, b} c)
    (hC : Monotone C) {M M' : Finset ℕ} (hM : M ⊆ Finset.Icc 1 (rk ⊤))
    (hM' : M' ⊆ Finset.Icc 1 (rk ⊤)) (hne : M ≠ M') :
    Disjoint (markingOutputs rk C M) (markingOutputs rk C M') := by
  refine Set.disjoint_left.2 fun z ⟨X, hX₀, hXz, hX⟩ ⟨X', hX'₀, hX'z, hX'⟩ ↦ hne ?_
  have heq {i : ℕ} (hi : i ≤ rk ⊤) : X i = X' i :=
    (isGLB_of_mem_markingOutputsFrom hinf hC hi (marking_le hC hX₀ hX hi)
      ⟨X, rfl, hXz, fun j _ ↦ hX j⟩).unique
    (isGLB_of_mem_markingOutputsFrom hinf hC hi (marking_le hC hX'₀ hX' hi)
      ⟨X', rfl, hX'z, fun j _ ↦ hX' j⟩)
  ext j
  by_cases hj : j ∈ Finset.Icc 1 (rk ⊤)
  · obtain ⟨hj₁, hjr⟩ := Finset.mem_Icc.1 hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
    rw [mem_iff_ne_of_marking_step (hX i hjr), mem_iff_ne_of_marking_step (hX' i hjr), heq hjr,
      heq (Nat.le_of_succ_le hjr)]
  · exact iff_of_false (fun hm ↦ hj (hM hm)) fun hm ↦ hj (hM' hm)

/-- If the order is finite and any two elements have a meet, then the outputs of different markings
of one monotone sequence, such as a complete flag, are different elements, so their numbers add up
to at most the number of all elements. -/
theorem sum_ncard_markingOutputs_le_card [Finite α] (hinf : ∀ a b : α, ∃ c, IsGLB {a, b} c)
    (hC : Monotone C) {T : Finset (Finset ℕ)} (hT : ∀ M ∈ T, M ⊆ Finset.Icc 1 (rk ⊤)) :
    ∑ M ∈ T, (markingOutputs rk C M).ncard ≤ Nat.card α := by
  have hdisj : (T : Set (Finset ℕ)).PairwiseDisjoint (markingOutputs rk C) :=
    fun M hM M' hM' hne ↦ disjoint_markingOutputs_of_monotone hinf hC (hT M hM) (hT M' hM') hne
  rw [← finsum_mem_coe_finset, ← T.finite_toSet.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj]
  exact Set.ncard_le_card _

/-- If the order is finite and any two elements have a meet, then the outputs of a family of
nonempty markings of one monotone sequence, such as a complete flag, are different elements other
than `⊥`, so their numbers add up to at most the number of such elements. -/
theorem sum_ncard_markingOutputs_le [Finite α] (hinf : ∀ a b : α, ∃ c, IsGLB {a, b} c)
    (hC : Monotone C) {T : Finset (Finset ℕ)}
    (hT : ∀ M ∈ T, M ⊆ Finset.Icc 1 (rk ⊤) ∧ M.Nonempty) :
    ∑ M ∈ T, (markingOutputs rk C M).ncard ≤ {x : α | x ≠ ⊥}.ncard := by
  have hempty : ∅ ∉ T := fun hmem ↦ Finset.not_nonempty_empty (hT ∅ hmem).2
  have hle := sum_ncard_markingOutputs_le_card hinf hC (T := insert ∅ T) (by simpa using
    fun M hM ↦ (hT M hM).1)
  rw [Finset.sum_insert hempty, ← Set.ncard_compl_add_ncard {(⊥ : α)}, Set.compl_singleton_eq,
    Set.ncard_singleton] at hle
  have hbot : (markingOutputs rk C ∅).Nonempty := ⟨⊥, fun _ ↦ ⊥, by simp⟩
  have hpos := hbot.ncard_pos
  lia

/-! ### Markings of a complete flag of a thin lattice -/

namespace IsThinLattice

/-- Bondarenko and Poliakova, Section 2, p. 3: at every step of a marking of the flag `C`, the
element before the step is the meet of the element after it with `C i`. The sequence `X` follows the
rules of `Order.markingOutputs`; the step `i` of the source is `i + 1` here. -/
theorem isGLB_marking_step (h : IsThinLattice rk) {C : ℕ → α} (hC : C ∈ rankFlags rk ⊥ ⊤)
    {M : Finset ℕ} {X : ℕ → α} (hX₀ : X 0 = ⊥)
    (hX : ∀ i < rk ⊤, (i + 1 ∉ M → X (i + 1) = X i) ∧
      (i + 1 ∈ M → X i ⋖ X (i + 1) ∧ X (i + 1) ≤ C (i + 1) ∧ ¬ X (i + 1) ≤ C i))
    {i : ℕ} (hi : i < rk ⊤) : IsGLB {X (i + 1), C i} (X i) :=
  isGLB_marking_step_of_monotone h.exists_isGLB (monotone_of_mem_rankFlags hC) hX₀ hX hi

/-- If `x < y` and `y` does not lie below `c`, then some cover of `x` below `y` does not lie below
`c`. -/
theorem exists_covBy_le_not_le_of_lt (h : IsThinLattice rk) {x y c : α} (hxy : x < y)
    (hyc : ¬ y ≤ c) : ∃ v, x ⋖ v ∧ v ≤ y ∧ ¬ v ≤ c := by
  by_contra! hcon
  exact hyc ((h.isLUB_covBy hxy).2 fun v hv ↦ hcon v hv.1 hv.2)

/-- The construction can always be completed: some cover of `x` below `C (p + 1)` is not below
`C p`. For `p > rk ⊤` no step is left, and `x` itself is an output. -/
theorem nonempty_markingOutputsFrom (h : IsThinLattice rk) (hC : C ∈ rankFlags rk ⊥ ⊤)
    (M : Finset ℕ) {p : ℕ} {x : α} (hx : x ≤ C p) : (markingOutputsFrom rk C M p x).Nonempty := by
  obtain hp | hp := lt_or_ge (rk ⊤) p
  · exact ⟨x, fun _ ↦ x, rfl, rfl, fun i hi hi' ↦ absurd (hi.trans_lt hi') hp.not_gt⟩
  induction hp using Nat.decreasingInduction generalizing x with
  | self => simp
  | of_succ p hp ih =>
    have hlt := apply_lt_apply_add_one_of_mem_rankFlags hC (by simpa [h.rk_bot] using hp)
    by_cases hpM : p + 1 ∈ M
    · obtain ⟨y, hy⟩ := h.exists_covBy_le_not_le_of_lt (hx.trans_lt hlt) hlt.not_ge
      obtain ⟨z, hz⟩ := ih hy.2.1
      exact ⟨z, (mem_markingOutputsFrom_iff hp).2 ⟨y, hz, fun hn ↦ absurd hpM hn, fun _ ↦ hy⟩⟩
    · obtain ⟨z, hz⟩ := ih (hx.trans hlt.le)
      exact ⟨z, (mem_markingOutputsFrom_iff hp).2
        ⟨x, hz, fun _ ↦ rfl, fun hmem ↦ absurd hmem hpM⟩⟩

/-- Bondarenko and Poliakova, Section 2, p. 3: a move always exists, so each marking of a complete
flag has at least one output. -/
theorem nonempty_markingOutputs (h : IsThinLattice rk) {C : ℕ → α} (hC : C ∈ rankFlags rk ⊥ ⊤)
    (M : Finset ℕ) : (markingOutputs rk C M).Nonempty := by
  rw [← markingOutputsFrom_zero_bot]
  exact h.nonempty_markingOutputsFrom hC M bot_le

/-- Bondarenko and Poliakova, Section 2, p. 3: different markings of one complete flag give
disjoint sets of outputs. -/
theorem disjoint_markingOutputs (h : IsThinLattice rk) {C : ℕ → α} (hC : C ∈ rankFlags rk ⊥ ⊤)
    {M M' : Finset ℕ} (hM : M ⊆ Finset.Icc 1 (rk ⊤)) (hM' : M' ⊆ Finset.Icc 1 (rk ⊤))
    (hne : M ≠ M') : Disjoint (markingOutputs rk C M) (markingOutputs rk C M') :=
  disjoint_markingOutputs_of_monotone h.exists_isGLB (monotone_of_mem_rankFlags hC) hM hM' hne

/-- A finite thin lattice of rank `r` has at least `2 ^ r` elements: each of the `2 ^ r` markings of
a complete flag has an output of its own. -/
theorem two_pow_le_card [Finite α] (h : IsThinLattice rk) : 2 ^ rk ⊤ ≤ Nat.card α := by
  obtain ⟨C, hC⟩ := h.nonempty_rankFlags (bot_le : (⊥ : α) ≤ ⊤)
  calc 2 ^ rk ⊤ = ∑ M ∈ (Finset.Icc 1 (rk ⊤)).powerset, 1 := by simp
    _ ≤ ∑ M ∈ (Finset.Icc 1 (rk ⊤)).powerset, (markingOutputs rk C M).ncard :=
      Finset.sum_le_sum fun M _ ↦ (h.nonempty_markingOutputs hC M).ncard_pos
    _ ≤ Nat.card α := sum_ncard_markingOutputs_le_card h.exists_isGLB
      (monotone_of_mem_rankFlags hC) fun _ ↦ Finset.mem_powerset.1

/-- Bondarenko and Poliakova, Section 2, p. 3: a finite thin lattice of rank `r` has at least
`2 ^ r - 1` elements other than `⊥`. -/
theorem two_pow_sub_one_le_ncard [Finite α] (h : IsThinLattice rk) :
    2 ^ rk ⊤ - 1 ≤ {x : α | x ≠ ⊥}.ncard := by
  grw [← Set.compl_singleton_eq, Set.ncard_compl, Set.ncard_singleton, h.two_pow_le_card]

end IsThinLattice

end Order
