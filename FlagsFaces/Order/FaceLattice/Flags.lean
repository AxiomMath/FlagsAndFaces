module

public import Challenge.FlagsAndFaces
public import FlagsFaces.Order.FaceLattice.Basic
import FlagsFaces.Analysis.GeomMean

/-!
# Complete flags of an interval

This file holds the basic facts on `Order.rankFlags`, `Order.flagAbundance` and
`Order.meanAbundance`. Most of them hold for any function `rk` on a partial order; the last section
is on thin lattices, such as the face lattice of a polytope.

## Main statements

* `Order.IsThinLattice.ncard_rankFlags_pos`: an interval `[a, b]` of a finite thin lattice with
  `a ≤ b` has a positive number of complete flags, that is, finitely many and at least one. More
  generally: `Order.ncard_rankFlags_pos`, with the two parts `Order.finite_rankFlags` and
  `Order.nonempty_rankFlags`.
* `Order.IsThinLattice.finite_of_finite_rankFlags`: a thin lattice with finitely many complete flags
  is finite.
* `Order.bijOn_rankFlags_prod`: a complete flag of `[a, b]` through `c` is a pair of
  complete flags, one of `[a, c]` and one of `[c, b]`.
* `Order.ncard_sep_rankFlags_apply_eq`, `Order.ncard_sep_rankFlags_apply_eq_and`: the number of the
  complete flags of `[a, b]` through `c`, also with a condition on the part up to `c`.
* `Order.bijOn_rankFlags_splice`: the complete flags that agree with a given one `C₀` outside the
  indices between `p` and `i` are the complete flags of `[C₀ p, C₀ i]`.

The elements of a complete flag of `[a, b]`:

* `Order.mem_rankFlags`: the definition of a complete flag, opened.
* `Order.apply_zero_of_mem_rankFlags`, `Order.apply_lt_apply_add_one_of_mem_rankFlags`,
  `Order.apply_eq_of_mem_rankFlags`: the first element is `a`, each element before the last is less
  than the next, and from the index `rk b - rk a` on each element is `b`.
* `Order.rk_apply_of_mem_rankFlags`, `Order.rk_apply_eq_min_of_mem_rankFlags`,
  `Order.rk_mem_Icc_of_mem_rankFlags`: their ranks.
* `Order.monotone_of_mem_rankFlags`, `Order.mem_Icc_of_mem_rankFlags`: they increase, and they lie
  in `[a, b]`.
* `Order.apply_covBy_apply_add_one_of_mem_rankFlags`: each is covered by the next, if `rk` is
  strictly monotone.
* `Order.apply_min_mem_rankFlags`, `Order.apply_add_mem_rankFlags`: the parts of a complete flag up
  to an index and from an index on are complete flags.

Flag abundances:

* `Order.ncard_rankFlags_eq`: the number of complete flags in terms of the flag abundance.
* `Order.rankFlags_self`, `Order.flagAbundance_self`, `Order.meanAbundance_self`: the interval
  `[a, a]` has one complete flag, so its flag abundance is `1`, and so is each mean `F_{i,i}`.
* `Order.rankFlags_eq_empty`, `Order.flagAbundance_eq_zero_of_not_le`: if `a ≤ b` fails, there is no
  complete flag, and the flag abundance is `0`.
* `Order.flagAbundance_nonneg`, `Order.meanAbundance_nonneg`: flag abundances and their means are
  nonnegative.
* `Order.meanAbundance_pos`: the mean flag abundance `F_{i,j}` is positive for `i ≤ j`.
* `Order.meanAbundance_zero_rk_top_eq_flagAbundance`,
  `Order.IsThinLattice.meanAbundance_zero_rk_top`: the mean `F_{0,r}` for `r = rk ⊤` is the flag
  abundance of `[⊥, ⊤]`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open scoped Nat

namespace Order

section PartialOrder

variable {α : Type*} [PartialOrder α] {rk : α → ℕ} {a b : α} {C : ℕ → α} {i : ℕ}

/-! ### The elements of a complete flag -/

/-- A sequence `C` is a complete flag of `[a, b]` if it starts at `a`, if each step before the end
goes up in the order and goes up one rank, and if it is constantly `b` from the end on. -/
theorem mem_rankFlags : C ∈ rankFlags rk a b ↔ C 0 = a ∧
    (∀ i, rk a + i < rk b → C i < C (i + 1) ∧ rk (C (i + 1)) = rk a + i + 1) ∧
    ∀ i, rk b ≤ rk a + i → C i = b := Iff.rfl

/-- A complete flag of `[a, b]` starts at `a`. -/
theorem apply_zero_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) : C 0 = a :=
  (mem_rankFlags.1 hC).1

/-- Each element of a complete flag of `[a, b]` before the last one is less than the next. The
function `rk` need not be monotone. -/
theorem apply_lt_apply_add_one_of_mem_rankFlags (hC : C ∈ rankFlags rk a b)
    (hi : rk a + i < rk b) : C i < C (i + 1) :=
  ((mem_rankFlags.1 hC).2.1 i hi).1

/-- From the index `rk b - rk a` on, a complete flag of `[a, b]` is `b`. -/
theorem apply_eq_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) (hi : rk b ≤ rk a + i) : C i = b :=
  (mem_rankFlags.1 hC).2.2 i hi

/-- The element at index `i` of a complete flag of `[a, b]` has rank `rk a + i`, as long as this is
at most `rk b`. -/
theorem rk_apply_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) (hi : rk a + i ≤ rk b) :
    rk (C i) = rk a + i := by
  cases i with
  | zero => rw [apply_zero_of_mem_rankFlags hC, add_zero]
  | succ i => exact ((mem_rankFlags.1 hC).2.1 i (by lia)).2

/-- If `[a, b]` has a complete flag, then `rk a ≤ rk b`. The function `rk` need not be monotone. -/
theorem rk_le_rk_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) : rk a ≤ rk b := by
  by_contra! hlt
  exact hlt.ne (congrArg rk ((apply_eq_of_mem_rankFlags hC (i := 0) hlt.le).symm.trans
    (apply_zero_of_mem_rankFlags hC)))

/-- The rank of the element at any index `i` of a complete flag of `[a, b]`. -/
theorem rk_apply_eq_min_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) (i : ℕ) :
    rk (C i) = min (rk a + i) (rk b) := by
  obtain hi | hi := le_total (rk a + i) (rk b)
  · rw [rk_apply_of_mem_rankFlags hC hi, min_eq_left hi]
  · rw [apply_eq_of_mem_rankFlags hC hi, min_eq_right hi]

/-- The ranks along a complete flag of `[a, b]` lie between `rk a` and `rk b`. -/
theorem rk_mem_Icc_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) (i : ℕ) :
    rk (C i) ∈ Set.Icc (rk a) (rk b) := by
  simp [rk_apply_eq_min_of_mem_rankFlags hC, rk_le_rk_of_mem_rankFlags hC]

/-- A complete flag is a monotone sequence. -/
theorem monotone_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) : Monotone C := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  obtain hi | hi := lt_or_ge (rk a + i) (rk b)
  · exact (apply_lt_apply_add_one_of_mem_rankFlags hC hi).le
  · rw [apply_eq_of_mem_rankFlags hC hi, apply_eq_of_mem_rankFlags hC (i := i + 1) (by lia)]

/-- If `rk` is strictly monotone, then each element of a complete flag of `[a, b]` before the last
one is covered by the next. -/
theorem apply_covBy_apply_add_one_of_mem_rankFlags (hrk : StrictMono rk)
    (hC : C ∈ rankFlags rk a b) (hi : rk a + i < rk b) : C i ⋖ C (i + 1) := by
  refine ⟨apply_lt_apply_add_one_of_mem_rankFlags hC hi, fun x hx hx' ↦ ?_⟩
  have hlt := hrk hx
  have hlt' := hrk hx'
  rw [rk_apply_of_mem_rankFlags hC hi.le] at hlt
  rw [rk_apply_of_mem_rankFlags hC (by lia)] at hlt'
  lia

/-- The elements of a complete flag of `[a, b]` lie in `[a, b]`. -/
theorem mem_Icc_of_mem_rankFlags (hC : C ∈ rankFlags rk a b) (i : ℕ) : C i ∈ Set.Icc a b := by
  have hle := monotone_of_mem_rankFlags hC (Nat.le_add_right i (rk b))
  rw [apply_eq_of_mem_rankFlags hC (i := i + rk b) (by lia)] at hle
  exact ⟨(apply_zero_of_mem_rankFlags hC).symm.trans_le
    (monotone_of_mem_rankFlags hC i.zero_le), hle⟩

/-! ### The parts of a complete flag -/

/-- The part of a complete flag of `[a, b]` up to the index `n` is a complete flag of
`[a, C n]`. -/
theorem apply_min_mem_rankFlags (hC : C ∈ rankFlags rk a b) (n : ℕ) :
    (fun i ↦ C (min i n)) ∈ rankFlags rk a (C n) := by
  have hn := rk_apply_eq_min_of_mem_rankFlags hC n
  refine mem_rankFlags.2 ⟨by simp [apply_zero_of_mem_rankFlags hC], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hrk := rk_apply_of_mem_rankFlags hC (i := i + 1) (by lia)
    rw [min_eq_left (show i ≤ n by lia), min_eq_left (show i + 1 ≤ n by lia)]
    exact ⟨apply_lt_apply_add_one_of_mem_rankFlags hC (by lia), by lia⟩
  · obtain hni | hin := le_or_gt n i
    · rw [min_eq_right hni]
    · rw [min_eq_left hin.le, apply_eq_of_mem_rankFlags hC (i := i) (by lia),
        apply_eq_of_mem_rankFlags hC (i := n) (by lia)]

/-- The part of a complete flag of `[a, b]` from the index `n` on is a complete flag of
`[C n, b]`. -/
theorem apply_add_mem_rankFlags (hC : C ∈ rankFlags rk a b) (n : ℕ) :
    (fun i ↦ C (n + i)) ∈ rankFlags rk (C n) b := by
  have hn := rk_apply_eq_min_of_mem_rankFlags hC n
  refine mem_rankFlags.2 ⟨by simp, fun i hi ↦ ?_,
    fun i hi ↦ apply_eq_of_mem_rankFlags hC (by lia)⟩
  have hrk := rk_apply_of_mem_rankFlags hC (i := n + i + 1) (by lia)
  rw [← add_assoc n i 1]
  exact ⟨apply_lt_apply_add_one_of_mem_rankFlags hC (by lia), by lia⟩

/-! ### The set of the complete flags -/

/-- If `a ≤ b` fails, then `[a, b]` has no complete flag. -/
theorem rankFlags_eq_empty (rk : α → ℕ) (hab : ¬ a ≤ b) : rankFlags rk a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hC ↦
    hab ((mem_Icc_of_mem_rankFlags hC 0).1.trans (mem_Icc_of_mem_rankFlags hC 0).2)

/-- The only complete flag of `[a, a]` is the constant sequence. -/
@[simp]
theorem rankFlags_self (rk : α → ℕ) (a : α) : rankFlags rk a a = {fun _ ↦ a} := by
  ext C
  constructor
  · exact fun hC ↦ funext fun i ↦ apply_eq_of_mem_rankFlags hC (Nat.le_add_right _ _)
  · rintro rfl
    exact mem_rankFlags.2 ⟨rfl, fun i hi ↦ by lia, fun _ _ ↦ rfl⟩

/-- An interval of a finite partial order has finitely many complete flags. -/
theorem finite_rankFlags [Finite α] (rk : α → ℕ) (a b : α) : (rankFlags rk a b).Finite := by
  refine Set.Finite.of_injOn (f := fun C (i : Fin (rk b - rk a)) ↦ C i) (Set.mapsTo_univ _ _)
    (fun C hC D hD hCD ↦ funext fun i ↦ ?_) Set.finite_univ
  obtain hi | hi := lt_or_ge i (rk b - rk a)
  · exact congrFun hCD ⟨i, hi⟩
  · rw [apply_eq_of_mem_rankFlags hC (i := i) (by lia),
      apply_eq_of_mem_rankFlags hD (i := i) (by lia)]

/-- If `rk` goes up by `1` at each cover, then an interval `[a, b]` with `a ≤ b` has a complete
flag. The assumptions on the order hold in every finite partial order. -/
theorem nonempty_rankFlags [WellFoundedGT α] [IsStronglyAtomic α]
    (hcov : ∀ {a b : α}, a ⋖ b → rk b = rk a + 1) (hab : a ≤ b) : (rankFlags rk a b).Nonempty := by
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    obtain rfl | hlt := hab.eq_or_lt
    · simp
    obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt hlt
    obtain ⟨C, hC⟩ := ih c hac.lt hcb
    have hrk := hcov hac
    have hrkcb := rk_le_rk_of_mem_rankFlags hC
    obtain ⟨hC0, hstep, hend⟩ := mem_rankFlags.1 hC
    refine ⟨fun i ↦ i.casesOn a C, mem_rankFlags.2 ⟨rfl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · cases i with
      | zero => simp [hC0, hac.lt, hrk]
      | succ i =>
        obtain ⟨hCi, hrkC⟩ := hstep i (by lia)
        exact ⟨hCi, by dsimp; lia⟩
    · cases i with
      | zero => lia
      | succ i => exact hend i (by lia)

/-- If `rk` goes up by `1` at each cover, then an interval `[a, b]` of a finite partial order with
`a ≤ b` has a positive number of complete flags. Since `Set.ncard` is `0` for an infinite set and
for the empty set, this says both that they are finitely many and that there is at least one. -/
theorem ncard_rankFlags_pos [Finite α] (hcov : ∀ {a b : α}, a ⋖ b → rk b = rk a + 1)
    (hab : a ≤ b) : 0 < (rankFlags rk a b).ncard :=
  (nonempty_rankFlags hcov hab).ncard_pos (finite_rankFlags rk a b)

/-! ### Flag abundances -/

/-- The number of the complete flags of `[a, b]` is `(rk b - rk a)!` times its flag abundance. -/
theorem ncard_rankFlags_eq (rk : α → ℕ) (a b : α) :
    ((rankFlags rk a b).ncard : ℝ) = ((rk b - rk a)! : ℝ) * flagAbundance rk a b := by
  rw [flagAbundance, mul_div_cancel₀ _ (by positivity)]

/-- If `a ≤ b` fails, then `[a, b]` has flag abundance `0`. -/
theorem flagAbundance_eq_zero_of_not_le (rk : α → ℕ) (hab : ¬ a ≤ b) :
    flagAbundance rk a b = 0 := by
  simp [flagAbundance, rankFlags_eq_empty rk hab]

/-- The interval `[a, a]` has flag abundance `1`. -/
@[simp]
theorem flagAbundance_self (rk : α → ℕ) (a : α) : flagAbundance rk a a = 1 := by
  simp [flagAbundance]

/-- Flag abundances are nonnegative. -/
theorem flagAbundance_nonneg (rk : α → ℕ) (a b : α) : 0 ≤ flagAbundance rk a b := by
  rw [flagAbundance]
  positivity

variable [BoundedOrder α]

/-- Bondarenko and Poliakova, Section 2, p. 3: the mean flag abundance `F_{i,i}` is `1`. Here `rk`
may be any function. -/
@[simp]
theorem meanAbundance_self (rk : α → ℕ) (i : ℕ) : meanAbundance rk i i = 1 := by
  simp [meanAbundance, Set.geomMean]

/-- Mean flag abundances are nonnegative. -/
theorem meanAbundance_nonneg (rk : α → ℕ) (i j : ℕ) : 0 ≤ meanAbundance rk i j := by
  rw [meanAbundance, Set.geomMean]
  exact Real.rpow_nonneg
    (finprod_nonneg fun _ ↦ finprod_nonneg fun _ ↦ flagAbundance_nonneg _ _ _) _

/-- If the number of the complete flags from `⊥` to `⊤` is finite and not `0`, then the mean flag
abundance `F_{0,r}` for `r = rk ⊤` is the flag abundance of `[⊥, ⊤]`. -/
theorem meanAbundance_zero_rk_top_eq_flagAbundance (h : (rankFlags rk (⊥ : α) ⊤).ncard ≠ 0) :
    meanAbundance rk 0 (rk ⊤) = flagAbundance rk ⊥ ⊤ := by
  have hfin := Set.finite_of_ncard_ne_zero h
  rw [meanAbundance, Set.geomMean, finprod_mem_congr rfl fun C hC ↦ by
      rw [apply_zero_of_mem_rankFlags hC,
        apply_eq_of_mem_rankFlags hC (i := rk ⊤) (Nat.le_add_left _ _)],
    finprod_mem_eq_finite_toFinset_prod _ hfin, Finset.prod_const,
    ← Set.ncard_eq_toFinset_card _ hfin, Real.pow_rpow_inv_natCast (flagAbundance_nonneg _ _ _) h]

end PartialOrder

/-! ### Complete flags through a given element -/

/-- A complete flag of `[a, c]` followed by one of `[c, b]` is a complete flag of `[a, b]`. -/
private theorem ite_mem_rankFlags {α : Type*} [PartialOrder α] {rk : α → ℕ} {a b c : α}
    {D E : ℕ → α} (hD : D ∈ rankFlags rk a c) (hE : E ∈ rankFlags rk c b) :
    (fun i ↦ if i ≤ rk c - rk a then D i else E (i - (rk c - rk a))) ∈ rankFlags rk a b := by
  have hac := rk_le_rk_of_mem_rankFlags hD
  have hcb := rk_le_rk_of_mem_rankFlags hE
  obtain ⟨S, hS⟩ : ∃ S : ℕ → α,
    S = fun i ↦ if i ≤ rk c - rk a then D i else E (i - (rk c - rk a)) := ⟨_, rfl⟩
  have hleft (i : ℕ) (hi : i ≤ rk c - rk a) : S i = D i := by simp [hS, hi]
  have hright (i : ℕ) (hi : rk c - rk a ≤ i) : S i = E (i - (rk c - rk a)) := by
    obtain rfl | hlt := hi.eq_or_lt
    · rw [hleft _ le_rfl, apply_eq_of_mem_rankFlags hD (by lia), Nat.sub_self,
        apply_zero_of_mem_rankFlags hE]
    · simp [hS, hlt.not_ge]
  rw [← hS]
  refine mem_rankFlags.2 ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hleft 0 (Nat.zero_le _), apply_zero_of_mem_rankFlags hD]
  · obtain hlt | hle := lt_or_ge i (rk c - rk a)
    · have hrk := rk_apply_of_mem_rankFlags hD (i := i + 1) (by lia)
      rw [hleft i hlt.le, hleft (i + 1) hlt]
      exact ⟨apply_lt_apply_add_one_of_mem_rankFlags hD (by lia), by lia⟩
    · have hrk := rk_apply_of_mem_rankFlags hE (i := i - (rk c - rk a) + 1) (by lia)
      rw [hright i hle, hright (i + 1) (by lia), Nat.sub_add_comm hle]
      exact ⟨apply_lt_apply_add_one_of_mem_rankFlags hE (by lia), by lia⟩
  · rw [hright i (by lia), apply_eq_of_mem_rankFlags hE (by lia)]

/-- Bondarenko and Poliakova, proof of Proposition C, p. 4: the parts of a complete flag of
`[a, b]` below and above an element `c` on it can be chosen independently. The flag `C` is cut at
the index `rk c - rk a` of `c`. This holds in any partial order with any function `rk`, since the
ranks along a flag are part of its definition. If `a ≤ c ≤ b` fails, there are no flags on either
side. -/
theorem bijOn_rankFlags_prod {α : Type*} [PartialOrder α] (rk : α → ℕ) (a b c : α) :
    Set.BijOn (fun C : ℕ → α ↦ (fun i ↦ C (min i (rk c - rk a)), fun i ↦ C (rk c - rk a + i)))
      {C ∈ rankFlags rk a b | C (rk c - rk a) = c} (rankFlags rk a c ×ˢ rankFlags rk c b) := by
  refine ⟨fun C ⟨hC, hc⟩ ↦ ?_, fun C ⟨_, _⟩ D ⟨_, _⟩ hCD ↦ funext fun i ↦ ?_,
    fun ⟨D, E⟩ hDE ↦ ?_⟩
  · exact ⟨by simpa [hc] using apply_min_mem_rankFlags hC (rk c - rk a),
      by simpa [hc] using apply_add_mem_rankFlags hC (rk c - rk a)⟩
  · obtain hi | hi := le_total i (rk c - rk a)
    · simpa [hi] using congrFun (congrArg Prod.fst hCD) i
    · simpa [hi] using congrFun (congrArg Prod.snd hCD) (i - (rk c - rk a))
  · rw [Set.prodMk_mem_set_prod_eq] at hDE
    obtain ⟨hD, hE⟩ := hDE
    have hDc : D (rk c - rk a) = c := apply_eq_of_mem_rankFlags hD (by lia)
    refine ⟨_, ⟨ite_mem_rankFlags hD hE, by simp [hDc]⟩,
      Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
    · obtain hi | hi := le_total i (rk c - rk a)
      · simp [hi]
      · simp [hi, hDc, apply_eq_of_mem_rankFlags hD (i := i) (by lia)]
    · cases i with
      | zero => simp [hDc, apply_zero_of_mem_rankFlags hE]
      | succ i => simp

/-- The complete flags of `[a, b]` through `c`, with a condition `p` that depends only on the part
up to `c`, are counted by the flags of `[a, c]` with that condition and the flags of `[c, b]`. Here
`n` is the index of `c`. -/
theorem ncard_sep_rankFlags_apply_eq_and {α : Type*} [PartialOrder α] {rk : α → ℕ} {a c : α}
    (b : α) {n : ℕ} (hn : rk c - rk a = n) {p : (ℕ → α) → Prop}
    (hp : ∀ C, p (fun i ↦ C (min i n)) ↔ p C) :
    {C ∈ rankFlags rk a b | C n = c ∧ p C}.ncard =
      {C ∈ rankFlags rk a c | p C}.ncard * (rankFlags rk c b).ncard := by
  subst hn
  have hcard := ((bijOn_rankFlags_prod rk a b c).inter_mapsTo (s₂ := {C | p C})
    (t₂ := {C | p C} ×ˢ Set.univ) (fun C hC ↦ ⟨(hp C).2 hC, Set.mem_univ _⟩)
    fun C hC ↦ (hp C).1 hC.2.1).ncard_eq
  rw [Set.prod_inter_prod, Set.inter_univ, Set.ncard_prod, Set.inter_ofPred_eq_sep,
    Set.inter_ofPred_eq_sep] at hcard
  simpa [and_assoc] using hcard

/-- The number of the complete flags of `[a, b]` through `c` is the product of the numbers of the
complete flags of `[a, c]` and of `[c, b]`. Here `n` is the index of `c`. -/
theorem ncard_sep_rankFlags_apply_eq {α : Type*} [PartialOrder α] {rk : α → ℕ} {a c : α}
    (b : α) {n : ℕ} (hn : rk c - rk a = n) :
    {C ∈ rankFlags rk a b | C n = c}.ncard =
      (rankFlags rk a c).ncard * (rankFlags rk c b).ncard := by
  rw [← hn, (bijOn_rankFlags_prod rk a b c).ncard_eq, Set.ncard_prod]

/-! ### Complete flags that agree with a given one outside a range of indices -/

/-- A complete flag `C₀` of `[a, b]` stays one if its part between the indices `p` and `i` is
replaced by any complete flag of `[C₀ p, C₀ i]`. For `i ≤ p` nothing is replaced. -/
private theorem splice_mem_rankFlags {α : Type*} [PartialOrder α] {rk : α → ℕ} {a b : α}
    {C₀ D : ℕ → α} (hC₀ : C₀ ∈ rankFlags rk a b) {p i : ℕ}
    (hD : D ∈ rankFlags rk (C₀ p) (C₀ i)) :
    (fun j ↦ if p < j ∧ j < i then D (j - p) else C₀ j) ∈ rankFlags rk a b := by
  have hrkp := rk_apply_eq_min_of_mem_rankFlags hC₀ p
  have hrki := rk_apply_eq_min_of_mem_rankFlags hC₀ i
  obtain ⟨S, hS⟩ : ∃ S : ℕ → α,
    S = fun j ↦ if p < j ∧ j < i then D (j - p) else C₀ j := ⟨_, rfl⟩
  have hout (j : ℕ) (hj : j ≤ p ∨ i ≤ j) : S j = C₀ j := by
    rw [hS]
    exact ite_eq_right (by lia)
  have hmid (j : ℕ) (hpj : p ≤ j) (hji : j ≤ i) : S j = D (j - p) := by
    obtain rfl | hpj := hpj.eq_or_lt
    · rw [hout p (Or.inl le_rfl), Nat.sub_self, apply_zero_of_mem_rankFlags hD]
    obtain rfl | hji := hji.eq_or_lt
    · rw [hout j (Or.inr le_rfl), apply_eq_of_mem_rankFlags hD (by lia)]
    · simp [hS, hpj, hji]
  rw [← hS]
  refine mem_rankFlags.2 ⟨(hout 0 (by lia)).trans (apply_zero_of_mem_rankFlags hC₀),
    fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
    by_cases hj' : p ≤ j ∧ j < i
  · have hrk := rk_apply_of_mem_rankFlags hD (i := j - p + 1) (by lia)
    rw [hmid j hj'.1 hj'.2.le, hmid (j + 1) (by lia) hj'.2, Nat.sub_add_comm hj'.1]
    exact ⟨apply_lt_apply_add_one_of_mem_rankFlags hD (by lia), by lia⟩
  · rw [hout j (by lia), hout (j + 1) (by lia)]
    exact (mem_rankFlags.1 hC₀).2.1 j hj
  · rw [hmid j hj'.1 hj'.2.le, apply_eq_of_mem_rankFlags hD (by lia),
      apply_eq_of_mem_rankFlags hC₀ (by lia)]
  · rw [hout j (by lia), apply_eq_of_mem_rankFlags hC₀ hj]

/-- The complete flags of `[a, b]` that agree with `C₀` outside the indices strictly between `p` and
`i` are the complete flags of `[C₀ p, C₀ i]`, put in place of that part of `C₀`. The indices may lie
after `rk b - rk a`, where every complete flag is `b`. -/
theorem bijOn_rankFlags_splice {α : Type*} [PartialOrder α] {rk : α → ℕ} {a b : α} {C₀ : ℕ → α}
    (hC₀ : C₀ ∈ rankFlags rk a b) {p i : ℕ} (hpi : p ≤ i) :
    Set.BijOn (fun D j ↦ if p < j ∧ j < i then D (j - p) else C₀ j)
      (rankFlags rk (C₀ p) (C₀ i))
      {C | C ∈ rankFlags rk a b ∧ ∀ j, j ≤ p ∨ i ≤ j → C j = C₀ j} := by
  have hrkp := rk_apply_eq_min_of_mem_rankFlags hC₀ p
  have hrki := rk_apply_eq_min_of_mem_rankFlags hC₀ i
  refine ⟨fun D hD ↦ ⟨splice_mem_rankFlags hC₀ hD, fun j hj ↦ ite_eq_right (by lia)⟩,
    fun D hD D' hD' heq ↦ funext fun j ↦ ?_,
    fun C ⟨hC, hCC⟩ ↦ ⟨fun j ↦ C (min (p + j) i), ?_, funext fun j ↦ ?_⟩⟩
  · obtain rfl | hj₀ := j.eq_zero_or_pos
    · rw [apply_zero_of_mem_rankFlags hD, apply_zero_of_mem_rankFlags hD']
    obtain hji | hji := lt_or_ge (p + j) i
    · simpa [hj₀, hji] using congrFun heq (p + j)
    · rw [apply_eq_of_mem_rankFlags hD (i := j) (by lia),
        apply_eq_of_mem_rankFlags hD' (i := j) (by lia)]
  · simpa [hpi, hCC p (Or.inl le_rfl), hCC i (Or.inr le_rfl)] using
      apply_add_mem_rankFlags (apply_min_mem_rankFlags hC i) p
  · by_cases hj : p < j ∧ j < i
    · simp [hj, show p + (j - p) = j by lia, hj.2.le]
    · simp [hj, hCC j (by lia)]

/-- `F_{i,j} > 0` for `i ≤ j`, for any function `rk`. If there are infinitely many complete flags,
the mean is `1` by convention. -/
theorem meanAbundance_pos {α : Type*} [PartialOrder α] [BoundedOrder α] (rk : α → ℕ) {i j : ℕ}
    (hij : i ≤ j) : 0 < meanAbundance rk i j := by
  rw [meanAbundance]
  obtain hs | hs := (rankFlags rk (⊥ : α) ⊤).finite_or_infinite
  swap
  · simp [hs.geomMean]
  refine Set.geomMean_pos fun C hC ↦ ?_
  have hbij := bijOn_rankFlags_splice hC hij
  have hfin := hbij.finite_iff_finite.2 (hs.subset (Set.sep_subset _ _))
  obtain ⟨D, hD, -⟩ := hbij.surjOn ⟨hC, fun _ _ ↦ rfl⟩
  have hcard : 0 < (rankFlags rk (C i) (C j)).ncard := (Set.ncard_pos hfin).2 ⟨D, hD⟩
  rw [flagAbundance]
  positivity

/-! ### Complete flags in a thin lattice -/

section BoundedOrder

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {rk : α → ℕ} {a b : α}

namespace IsThinLattice

/-- In a thin lattice, which may be infinite, an interval `[a, b]` with `a ≤ b` has a complete
flag. -/
protected theorem nonempty_rankFlags (h : IsThinLattice rk) (hab : a ≤ b) :
    (rankFlags rk a b).Nonempty :=
  have := h.rk_strictMono.wellFoundedLT
  have := h.wellFoundedGT
  Order.nonempty_rankFlags h.rk_covBy hab

/-- Bondarenko and Poliakova, Section 2, p. 3: the complete flags of an interval `[a, b]` with
`a ≤ b` can be counted, and their number is positive. Since `Set.ncard` is `0` for an infinite set
and for the empty set, this says both that they are finitely many and that there is at least
one. -/
protected theorem ncard_rankFlags_pos [Finite α] (h : IsThinLattice rk) (hab : a ≤ b) :
    0 < (rankFlags rk a b).ncard :=
  Order.ncard_rankFlags_pos h.rk_covBy hab

/-- An interval `[a, b]` of a thin lattice with finitely many complete flags is finite, since each
of its elements lies on a complete flag of `[a, b]`. -/
theorem finite_Icc_of_finite_rankFlags (h : IsThinLattice rk) (hfin : (rankFlags rk a b).Finite) :
    (Set.Icc a b).Finite := by
  refine (hfin.biUnion fun C _ ↦ (Set.finite_Iic (rk b)).image C).subset fun x ⟨hax, hxb⟩ ↦ ?_
  obtain ⟨D, hD⟩ := h.nonempty_rankFlags hax
  obtain ⟨E, hE⟩ := h.nonempty_rankFlags hxb
  obtain ⟨C, ⟨hC, hCx⟩, -⟩ := (bijOn_rankFlags_prod rk a b x).surjOn (Set.mk_mem_prod hD hE)
  exact Set.mem_biUnion hC
    ⟨_, (Nat.sub_le _ _).trans (h.rk_strictMono.monotone hxb), hCx⟩

/-- A thin lattice with finitely many complete flags is finite, since every element lies on a
complete flag. -/
theorem finite_of_finite_rankFlags (h : IsThinLattice rk)
    (hfin : (rankFlags rk (⊥ : α) ⊤).Finite) : Finite α := by
  simpa [Set.finite_univ_iff] using h.finite_Icc_of_finite_rankFlags hfin

/-- Bondarenko and Poliakova, Section 2, p. 3: the mean flag abundance `F_{0,r}` for `r = rk ⊤` is
the number of all complete flags divided by `r!`. -/
theorem meanAbundance_zero_rk_top [Finite α] (h : IsThinLattice rk) :
    meanAbundance rk 0 (rk ⊤) = (rankFlags rk (⊥ : α) ⊤).ncard / (rk ⊤)! := by
  rw [meanAbundance_zero_rk_top_eq_flagAbundance (h.ncard_rankFlags_pos bot_le).ne', flagAbundance,
    h.rk_bot, Nat.sub_zero]

end IsThinLattice

end BoundedOrder

end Order
