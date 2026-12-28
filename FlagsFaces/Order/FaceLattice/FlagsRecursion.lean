module

public import Challenge.FlagsAndFaces
import FlagsFaces.Order.FaceLattice.Flags
import Mathlib.Data.Set.Card.Arithmetic

/-!
# A recursion for the number of complete flags

This file counts the complete flags `Order.rankFlags rk a b` of an interval by their last element
but one. It also shows that an order embedding whose range contains an interval keeps the complete
flags of that interval.

## Main statements

* `Order.ncard_rankFlags_eq_finsum`: the number of the complete flags of `[a, b]` is the sum of the
  numbers of the complete flags of `[a, c]` over the elements `c < b` one rank below `b`.
* `Order.rankFlags_eq_singleton`: if `a < b` and `b` lies one rank above `a`, then `[a, b]` has
  exactly one complete flag.
* `Order.bijOn_rankFlags_comp`, `Order.ncard_rankFlags_map`: an order embedding that keeps the rank
  carries the complete flags of `[a, b]` to those of `[f a, f b]`, if its range contains
  `[f a, f b]`.
-/

public section

namespace Order

variable {α β : Type*} [PartialOrder α] [PartialOrder β] {rk : α → ℕ} {rk' : β → ℕ} {a b : α}

/-- If `a < b` and `b` lies one rank above `a`, then the only complete flag of `[a, b]` is
`a, b, b, ...`. -/
theorem rankFlags_eq_singleton (hab : a < b) (hrk : rk b = rk a + 1) :
    rankFlags rk a b = {fun i ↦ if i = 0 then a else b} := by
  ext C
  rw [Set.mem_singleton_iff]
  constructor
  · refine fun hC ↦ funext fun i ↦ ?_
    split_ifs with hi
    · rw [hi, apply_zero_of_mem_rankFlags hC]
    · exact apply_eq_of_mem_rankFlags hC (by lia)
  · rintro rfl
    refine mem_rankFlags.2 ⟨by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : i = 0 := by lia
      simpa using ⟨hab, hrk⟩
    · simp [show i ≠ 0 by lia]

/-- The complete flags of `[a, b]`, counted by their last element `c` before `b`: they are the
complete flags of the intervals `[a, c]`, each followed by `b`. -/
theorem ncard_rankFlags_eq_finsum (hab : rk a < rk b) (hfin : (rankFlags rk a b).Finite) :
    (rankFlags rk a b).ncard =
      ∑ᶠ c ∈ {c | c < b ∧ rk c + 1 = rk b}, (rankFlags rk a c).ncard := by
  obtain ⟨n, hn⟩ : ∃ n, rk b = rk a + n + 1 := ⟨rk b - rk a - 1, by lia⟩
  have hmem (C) (hC : C ∈ rankFlags rk a b) : C n < b ∧ rk (C n) + 1 = rk b := by
    have hlt := apply_lt_apply_add_one_of_mem_rankFlags hC (i := n) (by lia)
    rw [apply_eq_of_mem_rankFlags hC (i := n + 1) (by lia)] at hlt
    exact ⟨hlt, by rw [rk_apply_of_mem_rankFlags hC (by lia), hn]⟩
  have hfiber (c) (hc : c ∈ {c | c < b ∧ rk c + 1 = rk b}) :
      (rankFlags rk a c).ncard = {C ∈ rankFlags rk a b | C n = c}.ncard := by
    obtain ⟨hcb, hrk⟩ := hc
    rw [ncard_sep_rankFlags_apply_eq b (by lia), rankFlags_eq_singleton hcb hrk.symm,
      Set.ncard_singleton, mul_one]
  have hunion : rankFlags rk a b =
      ⋃ c ∈ (fun C ↦ C n) '' rankFlags rk a b, {C ∈ rankFlags rk a b | C n = c} := by
    ext C
    simpa using fun hC ↦ ⟨C, hC, rfl⟩
  have hdisj : ((fun C ↦ C n) '' rankFlags rk a b).PairwiseDisjoint
      fun c ↦ {C ∈ rankFlags rk a b | C n = c} :=
    fun c _ c' _ hne ↦ Set.disjoint_left.2 fun C hC hC' ↦ hne (hC.2.symm.trans hC'.2)
  rw [finsum_mem_congr rfl hfiber]
  conv_lhs => rw [hunion]
  rw [(hfin.image _).ncard_biUnion (fun c _ ↦ hfin.subset (Set.sep_subset _ _)) hdisj]
  refine finsum_mem_inter_support_eq' _ _ _ fun c hc ↦ ?_
  obtain ⟨C, hC, rfl⟩ := Set.nonempty_of_ncard_ne_zero hc
  exact iff_of_true ⟨C, hC, rfl⟩ (hmem C hC)

/-- An order embedding `f` that keeps the rank carries the complete flags of `[a, b]` to those of
`[f a, f b]`, if every element of `[f a, f b]` is a value of `f`. -/
theorem bijOn_rankFlags_comp (f : α ↪o β) (hrk : ∀ x, rk' (f x) = rk x)
    (hf : Set.Icc (f a) (f b) ⊆ Set.range f) :
    Set.BijOn (fun C : ℕ → α ↦ f ∘ C) (rankFlags rk a b) (rankFlags rk' (f a) (f b)) := by
  have hiff (C : ℕ → α) : f ∘ C ∈ rankFlags rk' (f a) (f b) ↔ C ∈ rankFlags rk a b := by
    simp [mem_rankFlags, hrk]
  refine ⟨fun C hC ↦ (hiff C).2 hC, f.injective.comp_left.injOn, fun D hD ↦ ?_⟩
  choose C hC using fun i ↦ hf (mem_Icc_of_mem_rankFlags hD i)
  obtain rfl : f ∘ C = D := funext hC
  exact ⟨C, (hiff C).1 hD, rfl⟩

/-- An order embedding `f` that keeps the rank keeps the number of the complete flags of `[a, b]`,
if every element of `[f a, f b]` is a value of `f`. -/
theorem ncard_rankFlags_map (f : α ↪o β) (hrk : ∀ x, rk' (f x) = rk x)
    (hf : Set.Icc (f a) (f b) ⊆ Set.range f) :
    (rankFlags rk' (f a) (f b)).ncard = (rankFlags rk a b).ncard :=
  (bijOn_rankFlags_comp f hrk hf).ncard_eq.symm

end Order
