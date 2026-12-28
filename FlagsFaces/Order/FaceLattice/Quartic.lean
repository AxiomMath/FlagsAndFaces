module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Order.FaceLattice.Basic
import FlagsFaces.Analysis.GeomMean
import FlagsFaces.Order.FaceLattice.Branching
import FlagsFaces.Order.FaceLattice.Cutting
import FlagsFaces.Order.FaceLattice.Flags
import FlagsFaces.Order.FaceLattice.FlagsDual
import FlagsFaces.Order.FaceLattice.Marking

/-!
# The quartic bound for the flags of a thin lattice

## Main statements

* `Order.IsThinLattice.choose_mul_meanAbundance_le_ncard`: in a finite thin lattice of rank `4k`,
  the number of elements other than `⊥` is at least `(3k choose 2k) F_{0,k} F_{k,2k}`.
* `Order.IsThinLattice.meanAbundance_dual`: duality turns `F_{i,j}` into `F_{r-j,r-i}`.
* `Order.IsThinLattice.ncard_rankFlags_div_factorial_le_pow_four`: inequality (4) of the source, for
  thin lattices.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open scoped Nat

namespace Order

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {rk : α → ℕ}

namespace IsThinLattice

/-- Bondarenko and Poliakova, Section 2, p. 3, after Proposition B: in a finite thin lattice of rank
`4 * k`, the number of the elements other than `⊥` is at least `(3k choose 2k) F_{0,k} F_{k,2k}`.
For `k = 0` this is false: it would say `1 ≤ 0`. -/
theorem choose_mul_meanAbundance_le_ncard [Finite α] (h : IsThinLattice rk) {k : ℕ} (hk : 1 ≤ k)
    (hrk : rk ⊤ = 4 * k) :
    ((3 * k).choose (2 * k) : ℝ) * (meanAbundance rk 0 k * meanAbundance rk k (2 * k)) ≤
      ({x : α | x ≠ ⊥}.ncard : ℝ) := by
  have hfin := finite_rankFlags rk (⊥ : α) ⊤
  have hne := h.nonempty_rankFlags (bot_le : (⊥ : α) ≤ ⊤)
  have hpos : (0 : ℝ) < (rankFlags rk (⊥ : α) ⊤).ncard := mod_cast hne.ncard_pos hfin
  set T := (Finset.Icc (k + 1) (4 * k)).powersetCard (2 * k) with hTdef
  have hT (M : Finset ℕ) (hM : M ∈ T) : M ⊆ Finset.Icc 1 (rk ⊤) ∧ M.Nonempty := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hM
    exact ⟨hrk ▸ hsub.trans (Finset.Icc_subset_Icc_left (by lia)),
      Finset.card_pos.1 (by lia)⟩
  have hTcard : T.card = (3 * k).choose (2 * k) := by
    rw [hTdef, Finset.card_powersetCard, Nat.card_Icc, show 4 * k + 1 - (k + 1) = 3 * k by lia]
  calc ((3 * k).choose (2 * k) : ℝ) * (meanAbundance rk 0 k * meanAbundance rk k (2 * k))
      ≤ ∑ M ∈ T, meanOutputs rk M := by
        rw [← hTcard, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun M hM ↦ ?_
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hM
        exact h.meanAbundance_mul_le_meanOutputs hrk hsub hcard
    _ ≤ ∑ M ∈ T, (∑ᶠ C ∈ rankFlags rk (⊥ : α) ⊤, ((markingOutputs rk C M).ncard : ℝ)) /
          (rankFlags rk (⊥ : α) ⊤).ncard := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        rw [meanOutputs]
        exact Set.geomMean_le_arith_mean hfin hne fun _ _ ↦ Nat.cast_nonneg _
    _ = (∑ C ∈ hfin.toFinset, ∑ M ∈ T, ((markingOutputs rk C M).ncard : ℝ)) /
          (rankFlags rk (⊥ : α) ⊤).ncard := by
        simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ ({x : α | x ≠ ⊥}.ncard : ℝ) := by
        rw [div_le_iff₀' hpos, Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun C hC ↦ ?_
        have hmono := monotone_of_mem_rankFlags (hfin.mem_toFinset.1 hC)
        exact mod_cast sum_ncard_markingOutputs_le h.exists_isGLB hmono hT

/-- Bondarenko and Poliakova, Section 2, p. 3, "Duality": the mean flag abundance `F_{i,j}` of the
order dual, with rank `rk ⊤ - rk x`, is `F_{r-j,r-i}` of the thin lattice, where `r = rk ⊤`. The
source has a finite lattice and `i ≤ j ≤ r`. In a finite lattice the equation holds for all `i` and
`j`, since a flag is constant after the step `r` and `F_{i,j} = 0` for `j < i ≤ r`. An infinite thin
lattice has infinitely many complete flags, and both sides are then `1` by the convention of
`Set.geomMean`. -/
theorem meanAbundance_dual (h : IsThinLattice rk) (i j : ℕ) :
    meanAbundance (fun x : αᵒᵈ ↦ rk ⊤ - rk (OrderDual.ofDual x)) i j =
      meanAbundance rk (rk ⊤ - j) (rk ⊤ - i) :=
  Order.meanAbundance_dual h.rk_bot i j

/-- Bondarenko and Poliakova, inequality (4), p. 3, for a thin lattice of rank `4 * k`; the elements
other than `⊥` take the place of the nonempty faces. The source is about finite lattices. In an
infinite thin lattice there are infinitely many complete flags, so `Set.ncard` counts them as `0`
and the bound says nothing. For `k = 0` the bound is false: the one flag is then compared with
`0`. -/
theorem ncard_rankFlags_div_factorial_le_pow_four (h : IsThinLattice rk) {k : ℕ} (hk : 1 ≤ k)
    (hrk : rk ⊤ = 4 * k) :
    ((rankFlags rk (⊥ : α) ⊤).ncard : ℝ) / ((4 * k)! : ℝ) ≤
      ({x : α | x ≠ ⊥}.ncard : ℝ) ^ 4 /
        ((Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
          ((3 * k).choose (2 * k) : ℝ) ^ 2) := by
  obtain hinf | hfin := (rankFlags rk (⊥ : α) ⊤).finite_or_infinite.symm
  · rw [hinf.ncard, Nat.cast_zero, zero_div]
    positivity
  have hα := h.finite_of_finite_rankFlags hfin
  have hdual : {x : αᵒᵈ | x ≠ ⊥}.ncard = {x : α | x ≠ ⊥}.ncard := by
    simp [← Set.compl_singleton_eq, Set.ncard_compl, Nat.card_congr OrderDual.ofDual]
  have hlow := h.choose_mul_meanAbundance_le_ncard hk hrk
  have hupp := h.dual.choose_mul_meanAbundance_le_ncard hk (by simp [h.rk_bot, hrk])
  rw [h.meanAbundance_dual, h.meanAbundance_dual, hdual, hrk,
    show 4 * k - k = 3 * k by lia, show 4 * k - 2 * k = 2 * k by lia, Nat.sub_zero] at hupp
  have hmult : (0 : ℝ) < Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) :=
    mod_cast Nat.multinomial_pos _ _
  have hchoose : (0 : ℝ) < (3 * k).choose (2 * k) := mod_cast Nat.choose_pos (by lia)
  refine (h.ncard_rankFlags_div_factorial_le_sq hk hrk).trans ?_
  have hmul := mul_le_mul hlow hupp (mul_nonneg hchoose.le
    (mul_nonneg (meanAbundance_nonneg rk _ _) (meanAbundance_nonneg rk _ _))) (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hmult (by positivity)]
  have hscale := mul_le_mul_of_nonneg_left hmul
    (mul_nonneg (sq_nonneg ({x : α | x ≠ ⊥}.ncard : ℝ)) hmult.le)
  linear_combination hscale

end IsThinLattice

end Order
