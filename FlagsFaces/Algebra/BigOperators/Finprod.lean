module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Comparing finite products fibre by fibre

This file supplements `Mathlib/Algebra/BigOperators/Finprod.lean`.

## Main statements

* `finprod_mem_le_finprod_mem_of_fiber`: a product of nonnegative factors over a finite set is at
  most another product if this holds over each fibre of a map.
-/

public section

/-- If `0 ≤ f i ≤ g i` on a nonempty finset, then `0 ≤ ∏ f ≤ ∏ g`. Unlike `Finset.prod_nonneg` and
`Finset.prod_le_prod₀`, this does not need `0 ≤ 1`, as there is no empty product. -/
private theorem Finset.Nonempty.prod_nonneg_and_prod_le_prod {ι R : Type*} [CommMonoidWithZero R]
    [Preorder R] [PosMulMono R] {t : Finset ι} (ht : t.Nonempty) {f g : ι → R}
    (h : ∀ i ∈ t, 0 ≤ f i ∧ f i ≤ g i) : 0 ≤ ∏ i ∈ t, f i ∧ ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := by
  have hmul : MulPosMono R := PosMulMono.toMulPosMono
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h
  | cons a t ha _ ih =>
    obtain ⟨⟨hfa, hfga⟩, ht⟩ := (Finset.forall_mem_cons ha _).1 h
    obtain ⟨hf, hfg⟩ := ih ht
    rw [Finset.prod_cons, Finset.prod_cons]
    exact ⟨mul_nonneg hfa hf, (mul_le_mul_of_nonneg_left hfg hfa).trans
      (mul_le_mul_of_nonneg_right hfga (hf.trans hfg))⟩

/-- Let `f` be nonnegative on a finite set `s`. If the product of `f` is at most the product of `g`
over each fibre in `s` of a map `φ`, then the same holds over `s`. -/
theorem finprod_mem_le_finprod_mem_of_fiber {β γ R : Type*} [CommMonoidWithZero R] [Preorder R]
    [PosMulMono R] {s : Set β} (hs : s.Finite) (φ : β → γ) {f g : β → R}
    (hf : ∀ c ∈ s, 0 ≤ f c)
    (H : ∀ c₀ ∈ s, ∏ᶠ c ∈ {c | c ∈ s ∧ φ c = φ c₀}, f c ≤ ∏ᶠ c ∈ {c | c ∈ s ∧ φ c = φ c₀}, g c) :
    ∏ᶠ c ∈ s, f c ≤ ∏ᶠ c ∈ s, g c := by
  classical
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simp
  have hmaps : ∀ c ∈ hs.toFinset, φ c ∈ hs.toFinset.image φ :=
    fun c hc ↦ Finset.mem_image_of_mem φ hc
  rw [finprod_mem_eq_finite_toFinset_prod _ hs, finprod_mem_eq_finite_toFinset_prod _ hs,
    ← Finset.prod_fiberwise_of_maps_to hmaps f, ← Finset.prod_fiberwise_of_maps_to hmaps g]
  refine (((hs.toFinset_nonempty.2 hne).image φ).prod_nonneg_and_prod_le_prod fun y hy ↦ ?_).2
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.1 hy
  have hfib : {c | c ∈ s ∧ φ c = φ c₀} = ↑(hs.toFinset.filter fun c ↦ φ c = φ c₀) := by
    ext; simp
  have hle := H c₀ (hs.mem_toFinset.1 hc₀)
  rw [hfib, finprod_mem_coe_finset, finprod_mem_coe_finset] at hle
  have hfibne : (hs.toFinset.filter fun c ↦ φ c = φ c₀).Nonempty :=
    ⟨c₀, Finset.mem_filter.2 ⟨hc₀, rfl⟩⟩
  exact ⟨(hfibne.prod_nonneg_and_prod_le_prod fun c hc ↦
    ⟨hf c (hs.mem_toFinset.1 (Finset.mem_filter.1 hc).1), le_rfl⟩).1, hle⟩
