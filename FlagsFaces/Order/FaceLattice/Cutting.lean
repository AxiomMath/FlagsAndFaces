module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Order.FaceLattice.Basic
import FlagsFaces.Analysis.GeomMean
import FlagsFaces.Order.FaceLattice.Flags
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Cutting the flags of a thin lattice into four parts

This file bounds the number of the complete flags of a thin lattice of rank `4 * k`, such as the
face lattice of a polytope, by the number of its elements and the mean flag abundances of four
intervals of rank `k`. The flags are sorted by their elements of ranks `k`, `2 * k` and `3 * k`:
there are few such triples, and the flags with a given triple are counted by the flags of the four
intervals between its elements.

## Main statements

* `Order.IsThinLattice.ncard_rankFlags_div_factorial_le_sq`: Proposition A of the source, for
  thin lattices.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open scoped Nat

namespace Order

/-- Filling the four intervals independently: in an interval of rank `4 * k`, the number of the
complete flags with the same elements at the indices `k`, `2 * k` and `3 * k` as `C`. -/
private theorem ncard_sep_rankFlags_prodMk_eq {α : Type*} [PartialOrder α] {rk : α → ℕ} {a b : α}
    {k : ℕ} (hrk : rk b = rk a + 4 * k) {C : ℕ → α} (hC : C ∈ rankFlags rk a b) :
    ({D ∈ rankFlags rk a b |
        (D k, D (2 * k), D (3 * k)) = (C k, C (2 * k), C (3 * k))}.ncard : ℝ) =
      flagAbundance rk (C 0) (C k) * flagAbundance rk (C k) (C (2 * k)) *
        flagAbundance rk (C (2 * k)) (C (3 * k)) * flagAbundance rk (C (3 * k)) (C (4 * k)) *
          (k ! : ℝ) ^ 4 := by
  have h1 : rk (C k) = rk a + k := rk_apply_of_mem_rankFlags hC (by lia)
  have h2 : rk (C (2 * k)) = rk a + 2 * k := rk_apply_of_mem_rankFlags hC (by lia)
  have h3 : rk (C (3 * k)) = rk a + 3 * k := rk_apply_of_mem_rankFlags hC (by lia)
  have hset : {D ∈ rankFlags rk a b |
      (D k, D (2 * k), D (3 * k)) = (C k, C (2 * k), C (3 * k))} =
      {D ∈ rankFlags rk a b | D (3 * k) = C (3 * k) ∧ D (2 * k) = C (2 * k) ∧ D k = C k} := by
    ext D
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
    tauto
  rw [hset,
    ncard_sep_rankFlags_apply_eq_and b (by lia) (p := fun D ↦ D (2 * k) = C (2 * k) ∧ D k = C k)
      fun D ↦ by simp [show 2 * k ≤ 3 * k by lia, show k ≤ 3 * k by lia],
    ncard_sep_rankFlags_apply_eq_and (C (3 * k)) (by lia) (p := fun D ↦ D k = C k)
      fun D ↦ by simp [show k ≤ 2 * k by lia],
    ncard_sep_rankFlags_apply_eq (C (2 * k)) (by lia), apply_zero_of_mem_rankFlags hC,
    apply_eq_of_mem_rankFlags hC (i := 4 * k) (by lia)]
  push_cast
  rw [ncard_rankFlags_eq rk a, ncard_rankFlags_eq rk (C k), ncard_rankFlags_eq rk (C (2 * k)),
    ncard_rankFlags_eq rk (C (3 * k)), show rk (C k) - rk a = k by lia,
    show rk (C (2 * k)) - rk (C k) = k by lia, show rk (C (3 * k)) - rk (C (2 * k)) = k by lia,
    show rk b - rk (C (3 * k)) = k by lia]
  ring

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {rk : α → ℕ}

namespace IsThinLattice

/-- The elements `a ≤ b ≤ d` at three indices `i ≤ j ≤ l` of a complete flag are determined by `b`
and some `x` that meets `b` in `a` and joins with `b` to `d`. So, if `a` is not `⊥`, there are at
most as many triples as pairs of elements other than `⊥`. -/
private theorem ncard_image_prodMk_le_sq [Finite α] (h : IsThinLattice rk) {i j l : ℕ} (hi : 0 < i)
    (hi' : i ≤ rk ⊤) (hij : i ≤ j) (hjl : j ≤ l) :
    ((fun C : ℕ → α ↦ (C i, C j, C l)) '' rankFlags rk ⊥ ⊤).ncard ≤ {x : α | x ≠ ⊥}.ncard ^ 2 := by
  rw [sq, ← Set.ncard_prod, Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine Finset.card_le_card_of_forall_subsingleton
    (fun t p ↦ t.2.1 = p.1 ∧ IsGLB {p.2, p.1} t.1 ∧ IsLUB {p.2, p.1} t.2.2) (fun t ht ↦ ?_) ?_
  · obtain ⟨C, hC, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
    have hmono := monotone_of_mem_rankFlags hC
    have hne : C i ≠ ⊥ := fun hbot ↦ by
      have hrank := rk_apply_of_mem_rankFlags hC (i := i) (by rwa [h.rk_bot, zero_add])
      rw [hbot] at hrank
      lia
    obtain ⟨x, -, hglb, hlub⟩ := h.exists_isGLB_isLUB (hmono hij) (hmono hjl)
    exact ⟨(C j, x), (Set.Finite.mem_toFinset _).2
      ⟨ne_bot_of_le_ne_bot hne (hmono hij), ne_bot_of_le_ne_bot hne (hglb.1 (by simp))⟩,
      rfl, hglb, hlub⟩
  · rintro p - ⟨a, b, d⟩ ⟨-, hb, ha, hd⟩ ⟨a', b', d'⟩ ⟨-, hb', ha', hd'⟩
    exact Prod.ext (ha.unique ha') (Prod.ext (hb.trans hb'.symm) (hd.unique hd'))

/-- Bondarenko and Poliakova, Proposition A (Cutting), p. 3, for a thin lattice of rank `4 * k`; the
elements other than `⊥` take the place of the nonempty faces. The source is about finite lattices.
In an infinite thin lattice there are infinitely many complete flags, so `Set.ncard` counts them as
`0` and the bound says nothing. For `k = 0` the bound is false: the one flag is then compared with
`0`. -/
theorem ncard_rankFlags_div_factorial_le_sq (h : IsThinLattice rk) {k : ℕ} (hk : 1 ≤ k)
    (hrk : rk ⊤ = 4 * k) :
    ((rankFlags rk (⊥ : α) ⊤).ncard : ℝ) / ((4 * k)! : ℝ) ≤
      ({x : α | x ≠ ⊥}.ncard : ℝ) ^ 2 /
          (Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
        (meanAbundance rk 0 k * meanAbundance rk k (2 * k) *
          meanAbundance rk (2 * k) (3 * k) * meanAbundance rk (3 * k) (4 * k)) := by
  obtain hinf | hfin := (rankFlags rk (⊥ : α) ⊤).finite_or_infinite.symm
  · rw [hinf.ncard, Nat.cast_zero, zero_div]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg
      (meanAbundance_nonneg rk _ _) (meanAbundance_nonneg rk _ _)) (meanAbundance_nonneg rk _ _))
      (meanAbundance_nonneg rk _ _))
  have hα := h.finite_of_finite_rankFlags hfin
  have hne := h.nonempty_rankFlags (bot_le : (⊥ : α) ≤ ⊤)
  have hbound := (Set.ncard_le_ncard_image_mul_geomMean (rankFlags rk (⊥ : α) ⊤)
    fun C ↦ (C k, C (2 * k), C (3 * k))).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (h.ncard_image_prodMk_le_sq hk (by lia) (by lia) (by lia)))
      (Set.geomMean_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  have hrk' : rk (⊤ : α) = rk ⊥ + 4 * k := by rw [h.rk_bot, zero_add, hrk]
  rw [Set.geomMean_congr fun C hC ↦ ncard_sep_rankFlags_prodMk_eq hrk' hC,
    Set.geomMean_mul fun _ _ ↦ by positivity,
    Set.geomMean_mul fun _ _ ↦ flagAbundance_nonneg _ _ _,
    Set.geomMean_mul fun _ _ ↦ flagAbundance_nonneg _ _ _,
    Set.geomMean_mul fun _ _ ↦ flagAbundance_nonneg _ _ _,
    Set.geomMean_const hfin hne (by positivity), Nat.cast_pow, ← meanAbundance, ← meanAbundance,
    ← meanAbundance, ← meanAbundance] at hbound
  have hmult : (k ! : ℝ) ^ 4 * Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) = (4 * k)! :=
    mod_cast by simpa using Nat.multinomial_spec Finset.univ fun _ : Fin 4 ↦ k
  have hmult_pos : (0 : ℝ) < Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) :=
    mod_cast Nat.multinomial_pos _ _
  rw [← hmult, div_le_iff₀ (by positivity)]
  refine hbound.trans_eq ?_
  field

end IsThinLattice

end Order
