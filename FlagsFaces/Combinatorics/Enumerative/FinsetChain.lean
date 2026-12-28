module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin

/-!
# Counting the complete chains of subsets of a finite type

A complete chain `s 0 ⊂ s 1 ⊂ ... ⊂ s (n - 1)` of nonempty subsets of a type with `n` elements, in
which `s i` has `i + 1` elements, adds one element at each step. So it is the same as an order of
the elements, and there are `n !` such chains.

## Main statements

* `Finset.ncard_setOfPred_card_eq_and_strictMono`: the number of these chains is `n !`.
-/

public section

open scoped Nat

namespace Finset

/-- In a type with `n` elements there are `n !` chains `s 0 ⊂ s 1 ⊂ ... ⊂ s (n - 1)` of finite sets
in which `s i` has `i + 1` elements. -/
theorem ncard_setOfPred_card_eq_and_strictMono {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : Fintype.card ι = n) :
    {s : Fin n → Finset ι | (∀ i, #(s i) = (i : ℕ) + 1) ∧ StrictMono s}.ncard = n ! := by
  classical
  let f (σ : Fin n ≃ ι) (i : Fin n) : Finset ι := (Iic i).map σ.toEmbedding
  have hle {σ τ : Fin n ≃ ι} (h : f σ = f τ) (i : Fin n) : τ.symm (σ i) ≤ i := by
    have hi : σ i ∈ f τ i := h ▸ by simp [f]
    simpa [f, Finset.mem_map_equiv] using hi
  have hf : Function.Injective f := fun σ τ h ↦ Equiv.ext fun i ↦ by
    have h1 := hle h.symm (τ.symm (σ i))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
    exact τ.symm_apply_eq.1 ((hle h i).antisymm h1)
  have hrange : {s : Fin n → Finset ι | (∀ i, #(s i) = (i : ℕ) + 1) ∧ StrictMono s} =
      Set.range f := by
    ext s
    constructor
    · rintro ⟨hc, hs⟩
      have hnew (i : Fin n) : ∃ x ∈ s i, ∀ j < i, x ∉ s j := by
        obtain ⟨_ | k, hi⟩ := i
        · obtain ⟨x, hx⟩ := card_pos.1 ((Nat.succ_pos _).trans_eq (hc ⟨0, hi⟩).symm)
          exact ⟨x, hx, fun j hj ↦ absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero j)⟩
        · have hk : (⟨k, k.lt_succ_self.trans hi⟩ : Fin n) < ⟨k + 1, hi⟩ :=
            Fin.lt_def.2 k.lt_succ_self
          obtain ⟨x, hx, hxk⟩ := exists_of_ssubset (hs hk)
          exact ⟨x, hx, fun j hj hxj ↦
            hxk (hs.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 hj))) hxj)⟩
      choose σ hσ hσ' using hnew
      have hinj : Function.Injective σ := .of_lt_imp_ne fun i j hij h ↦ hσ' j i hij (h ▸ hσ i)
      have hbij := (Fintype.bijective_iff_injective_and_card σ).2 ⟨hinj, by simp [hn]⟩
      refine ⟨.ofBijective σ hbij, funext fun i ↦
        eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [f, hc])⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
      exact hs.monotone (mem_Iic.1 hj) (hσ j)
    · rintro ⟨σ, rfl⟩
      exact ⟨fun i ↦ by simp [f], fun i j hij ↦ map_ssubset_map.2 (Iic_ssubset_Iic.2 hij)⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq hn).symm,
    Fintype.card_fin]

end Finset
