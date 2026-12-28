module

public import Challenge.FlagsAndFaces
import FlagsFaces.Order.FaceLattice.Flags

/-!
# Complete flags in the order dual

A complete flag of an interval `[a, b]`, read backwards, is a complete flag of the interval `[b, a]`
of the order dual. The order dual has the rank function `r - rk x`, where `r` is at least the rank
of `b`. Nothing is asked of the ranks of the other elements: along a complete flag they are at most
`rk b`.

## Main statements

* `Order.bijOn_rankFlags_dual`: reading backwards is a bijection between the complete flags.
* `Order.flagAbundance_dual`: an interval and its dual have the same flag abundance.
* `Order.meanAbundance_dual`: duality turns the mean `F_{i,j}` into `F_{r-j,r-i}`, where `r = rk ⊤`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Order

variable {α : Type*} [PartialOrder α] {rk : α → ℕ}

/-- A strictly antitone map that turns the ranks along a complete flag of `[a, b]` around carries
this flag, read backwards, to a complete flag of `[f b, f a]`. -/
private theorem reverse_mem_rankFlags {β : Type*} [PartialOrder β] {rk' : β → ℕ} {f : α → β}
    (hf : StrictAnti f) {r : ℕ} {a b : α} {C : ℕ → α} (hr : ∀ i, rk' (f (C i)) + rk (C i) = r)
    (hC : C ∈ rankFlags rk a b) :
    (fun i ↦ f (C (rk b - rk a - i))) ∈ rankFlags rk' (f b) (f a) := by
  have ha := hr 0
  have hb := hr (rk b - rk a)
  rw [apply_zero_of_mem_rankFlags hC] at ha
  rw [apply_eq_of_mem_rankFlags hC (by lia)] at hb
  refine mem_rankFlags.2 ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [apply_eq_of_mem_rankFlags hC (i := rk b - rk a) (by lia)]
  · have hlt := apply_lt_apply_add_one_of_mem_rankFlags hC (i := rk b - rk a - (i + 1)) (by lia)
    rw [show rk b - rk a - (i + 1) + 1 = rk b - rk a - i by lia] at hlt
    have hrk := rk_apply_of_mem_rankFlags hC (i := rk b - rk a - (i + 1)) (by lia)
    have hrC := hr (rk b - rk a - (i + 1))
    exact ⟨hf hlt, by lia⟩
  · simp [show rk b - rk a - i = 0 by lia, apply_zero_of_mem_rankFlags hC]

/-- A complete flag read backwards twice is the flag itself. -/
private theorem rankFlags_apply_sub_sub {a b : α} {C : ℕ → α} (hC : C ∈ rankFlags rk a b) (i : ℕ) :
    C (rk b - rk a - (rk b - rk a - i)) = C i := by
  obtain hi | hi := le_total i (rk b - rk a)
  · rw [Nat.sub_sub_self hi]
  · rw [apply_eq_of_mem_rankFlags hC (i := i) (by lia), apply_eq_of_mem_rankFlags hC (by lia)]

/-- If `rk b ≤ r`, then `rk x ≤ r` for each element `x` of a complete flag of the interval `[b, a]`
of the order dual, with rank `r - rk x`: after the first element the dual rank is positive. -/
private theorem rk_ofDual_apply_le {r : ℕ} {a b : α} (hb : rk b ≤ r) {D : ℕ → αᵒᵈ}
    (hD : D ∈ rankFlags (fun x : αᵒᵈ ↦ r - rk (OrderDual.ofDual x))
      (OrderDual.toDual b) (OrderDual.toDual a)) (i : ℕ) : rk (OrderDual.ofDual (D i)) ≤ r := by
  by_contra! hlt
  have hmin := rk_apply_eq_min_of_mem_rankFlags hD i
  simp only [OrderDual.ofDual_toDual] at hmin
  have hDi : D i = D 0 := by
    obtain rfl | hi := i.eq_zero_or_pos
    · rfl
    · rw [apply_eq_of_mem_rankFlags hD (i := i) (by simp only [OrderDual.ofDual_toDual]; lia),
        apply_eq_of_mem_rankFlags hD (i := 0) (by simp only [OrderDual.ofDual_toDual]; lia)]
  rw [hDi, apply_zero_of_mem_rankFlags hD, OrderDual.ofDual_toDual] at hlt
  exact hlt.not_ge hb

/-- Reading a flag backwards is a bijection from the complete flags of `[a, b]` to those of the
interval `[b, a]` of the order dual, with rank `r - rk x` for any `r` that is at least `rk b`. -/
theorem bijOn_rankFlags_dual {r : ℕ} {b : α} (hb : rk b ≤ r) (a : α) :
    Set.BijOn (fun (C : ℕ → α) i ↦ OrderDual.toDual (C (rk b - rk a - i))) (rankFlags rk a b)
      (rankFlags (fun x : αᵒᵈ ↦ r - rk (OrderDual.ofDual x))
        (OrderDual.toDual b) (OrderDual.toDual a)) := by
  have hlen : r - rk a - (r - rk b) = rk b - rk a := by lia
  refine Set.InvOn.bijOn (f' := fun D i ↦ OrderDual.ofDual (D (rk b - rk a - i)))
    ⟨fun C hC ↦ funext fun i ↦ ?_, fun D hD ↦ funext fun i ↦ ?_⟩ (fun C hC ↦ ?_) fun D hD ↦ ?_
  · simpa using rankFlags_apply_sub_sub hC i
  · simpa [hlen] using rankFlags_apply_sub_sub hD i
  · exact reverse_mem_rankFlags (f := OrderDual.toDual)
      (fun _ _ hxy ↦ OrderDual.toDual_lt_toDual.2 hxy)
      (fun i ↦ by simpa using Nat.sub_add_cancel ((rk_mem_Icc_of_mem_rankFlags hC i).2.trans hb)) hC
  · simpa [hlen] using reverse_mem_rankFlags (rk' := rk) (f := OrderDual.ofDual)
      (fun _ _ hxy ↦ OrderDual.ofDual_lt_ofDual.2 hxy)
      (fun i ↦ Nat.add_sub_cancel' (rk_ofDual_apply_le hb hD i)) hD

/-- The flag abundance of an interval `[a, b]` is that of the reversed interval of the order dual,
with rank `r - rk x` for any `r` that is at least `rk b`. -/
theorem flagAbundance_dual {r : ℕ} {b : α} (hb : rk b ≤ r) (a : α) :
    flagAbundance (fun x : αᵒᵈ ↦ r - rk (OrderDual.ofDual x))
      (OrderDual.toDual b) (OrderDual.toDual a) = flagAbundance rk a b := by
  have hlen : r - rk a - (r - rk b) = rk b - rk a := by lia
  simp [flagAbundance, (bijOn_rankFlags_dual hb a).ncard_eq, hlen]

/-- Bondarenko and Poliakova, Section 2, p. 3, "Duality", for any bounded partial order with a
function `rk` that is `0` at `⊥`: the mean flag abundance `F_{i,j}` of the order dual, with rank
`rk ⊤ - rk x`, is `F_{r-j,r-i}` of the order itself, where `r = rk ⊤`. The function `rk` may be
greater than `r` at an element that lies on no complete flag. -/
theorem meanAbundance_dual [BoundedOrder α] (hbot : rk ⊥ = 0) (i j : ℕ) :
    meanAbundance (fun x : αᵒᵈ ↦ rk ⊤ - rk (OrderDual.ofDual x)) i j =
      meanAbundance rk (rk ⊤ - j) (rk ⊤ - i) := by
  have hbij := bijOn_rankFlags_dual (le_refl (rk ⊤)) ⊥
  rw [OrderDual.toDual_top, OrderDual.toDual_bot] at hbij
  rw [meanAbundance, meanAbundance, Set.geomMean, Set.geomMean, hbij.ncard_eq]
  congr 1
  refine (finprod_mem_eq_of_bijOn _ hbij fun C hC ↦ ?_).symm
  rw [flagAbundance_dual (rk_mem_Icc_of_mem_rankFlags hC _).2, hbot, Nat.sub_zero]

end Order
