module

public import Challenge.FlagsAndFaces
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Geometry.Convex.Polytope.FaceLattice
import FlagsFaces.Geometry.Convex.Polytope.Flags
import FlagsFaces.Order.FaceLattice.Flags
import FlagsFaces.Order.FaceLattice.FlagsRecursion
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Products of convex polytopes

This file describes the faces of a product of two sets in real vector spaces, and shows how the
dimension, the number of nonempty faces and the number of complete flags of convex polytopes behave
under products.

## Main statements

* `Convex.IsFace.prod`, `Convex.isFace_prod_iff`: the faces of `P ×ˢ Q` are the products of a face
  of `P` and a face of `Q`.
* `Convex.polytopeDim_prod`: the dimensions of two nonempty sets add in the product, if they are
  finite.
* `Convex.IsPolytope.prod`: the product of two polytopes is a polytope.
* `Convex.IsPolytope.polytopeDim_prod`: the dimensions of two polytopes add in the product.
* `Convex.numFaces_prod`: the number of nonempty faces is multiplicative.
* `Convex.IsPolytope.numFlags_eq_finsum`: the number of the complete flags of a polytope of positive
  dimension is the sum of the numbers of the complete flags of its facets.
* `Convex.numFlags_prod`: if `P` and `Q` have the finite dimensions `d` and `e`, then `P ×ˢ Q` has
  `(d + e).choose d * F(P) * F(Q)` complete flags.
* `Convex.numFlags_prod_div_factorial`, `Convex.IsPolytope.numFlags_prod_div_factorial`: the number
  of complete flags, divided by the factorial of the dimension, is multiplicative for sets of finite
  dimension, such as polytopes.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open scoped Nat

namespace Convex

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {P : Set V} {Q : Set W}

/-! ### Faces of a product -/

/-- A linear functional on `V × W` is a sum of two, and it is greatest on `P × Q` where both
summands are greatest. -/
private theorem setOfPred_coprod_le {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W]
    [Module ℝ W] (P : Set V) (Q : Set W) (l : V →ₗ[ℝ] ℝ) (m : W →ₗ[ℝ] ℝ) :
    {z | z ∈ P ×ˢ Q ∧ ∀ w ∈ P ×ˢ Q, l.coprod m w ≤ l.coprod m z} =
      {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} ×ˢ {x | x ∈ Q ∧ ∀ y ∈ Q, m y ≤ m x} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    exact ⟨⟨hx, fun x' hx' ↦ by simpa using h (x', y) ⟨hx', hy⟩⟩,
      ⟨hy, fun y' hy' ↦ by simpa using h (x, y') ⟨hx, hy'⟩⟩⟩
  · rintro ⟨⟨hx, hl⟩, hy, hm⟩
    exact ⟨⟨hx, hy⟩, fun w hw ↦ by simpa using add_le_add (hl _ hw.1) (hm _ hw.2)⟩

/-- The product of a face of `P` and a face of `Q` is a face of `P ×ˢ Q`. -/
theorem IsFace.prod {F : Set V} {G : Set W} (hF : IsFace P F) (hG : IsFace Q G) :
    IsFace (P ×ˢ Q) (F ×ˢ G) := by
  obtain rfl | hF₀ := F.eq_empty_or_nonempty
  · exact isFace_iff.2 (.inl Set.empty_prod)
  obtain rfl | hG₀ := G.eq_empty_or_nonempty
  · exact isFace_iff.2 (.inl Set.prod_empty)
  obtain ⟨l, hl⟩ := hF.exists_eq_setOfPred hF₀
  obtain ⟨m, hm⟩ := hG.exists_eq_setOfPred hG₀
  exact isFace_iff.2 (.inr (.inr ⟨l.coprod m, by rw [setOfPred_coprod_le, ← hl, ← hm]⟩))

/-- The faces of `P ×ˢ Q` are the products of a face of `P` and a face of `Q`. -/
theorem isFace_prod_iff {H : Set (V × W)} :
    IsFace (P ×ˢ Q) H ↔ ∃ F G, IsFace P F ∧ IsFace Q G ∧ H = F ×ˢ G := by
  refine ⟨fun hH ↦ ?_, fun ⟨F, G, hF, hG, hH⟩ ↦ hH ▸ hF.prod hG⟩
  obtain rfl | rfl | ⟨l, rfl⟩ := isFace_iff.1 hH
  · exact ⟨∅, ∅, isFace_empty P, isFace_empty Q, Set.empty_prod.symm⟩
  · exact ⟨P, Q, isFace_self P, isFace_self Q, rfl⟩
  · rw [← l.coprod_comp_inl_inr, setOfPred_coprod_le]
    exact ⟨_, _, isFace_setOfPred_forall_le P _, isFace_setOfPred_forall_le Q _, rfl⟩

/-! ### Products of polytopes and their dimension -/

/-- The dimensions of two nonempty sets add in the product, if the affine hulls of the sets have
finite dimension. -/
theorem polytopeDim_prod {F : Set V} {G : Set W} [FiniteDimensional ℝ (vectorSpan ℝ F)]
    [FiniteDimensional ℝ (vectorSpan ℝ G)] (hF : F.Nonempty) (hG : G.Nonempty) :
    polytopeDim (F ×ˢ G) = polytopeDim F + polytopeDim G := by
  rw [polytopeDim, polytopeDim, polytopeDim, vectorSpan_prod_eq hF hG,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- Bondarenko and Poliakova, proof of Theorem 1, p. 5: the product of two polytopes is a
polytope. The source uses this without saying so: it applies its inequality (4), which is stated for
polytopes, to the product of copies of `P` and a tetrahedron. -/
theorem IsPolytope.prod (hP : IsPolytope P) (hQ : IsPolytope Q) : IsPolytope (P ×ˢ Q) := by
  refine isPolytope_iff.2 ⟨hP.nonempty.prod hQ.nonempty, ?_⟩
  obtain ⟨-, S, rfl⟩ := isPolytope_iff.1 hP
  obtain ⟨-, T, rfl⟩ := isPolytope_iff.1 hQ
  exact ⟨S ×ˢ T, by rw [Finset.coe_product, convexHull_prod]⟩

/-- Bondarenko and Poliakova, proof of Theorem 1, p. 5: the dimensions of two polytopes add in the
product. -/
theorem IsPolytope.polytopeDim_prod (hP : IsPolytope P) (hQ : IsPolytope Q) :
    polytopeDim (P ×ˢ Q) = polytopeDim P + polytopeDim Q := by
  have hfinP := hP.finiteDimensional_vectorSpan_of_subset subset_rfl
  have hfinQ := hQ.finiteDimensional_vectorSpan_of_subset subset_rfl
  exact Convex.polytopeDim_prod hP.nonempty hQ.nonempty

/-! ### The number of faces of a product -/

/-- Bondarenko and Poliakova, proof of Theorem 1, p. 5: `N(P)` multiplies under Cartesian products,
since the nonempty faces of a product are the pairs of nonempty faces. The source takes polytopes;
any sets `P` and `Q` will do. (If one of them has infinitely many faces and the other is not empty,
both sides are `0` by the convention of `Set.ncard`.) -/
theorem numFaces_prod (P : Set V) (Q : Set W) :
    numFaces (P ×ˢ Q) = numFaces P * numFaces Q := by
  have himage : {H | IsFace (P ×ˢ Q) H ∧ H.Nonempty} = (fun p : Set V × Set W ↦ p.1 ×ˢ p.2) ''
      ({F | IsFace P F ∧ F.Nonempty} ×ˢ {G | IsFace Q G ∧ G.Nonempty}) := by
    ext H
    constructor
    · rintro ⟨hH, hne⟩
      obtain ⟨F, G, hF, hG, rfl⟩ := isFace_prod_iff.1 hH
      exact ⟨(F, G), ⟨⟨hF, hne.fst⟩, hG, hne.snd⟩, rfl⟩
    · rintro ⟨⟨F, G⟩, ⟨hF, hG⟩, rfl⟩
      exact ⟨hF.1.prod hG.1, hF.2.prod hG.2⟩
  rw [numFaces, numFaces, numFaces, himage, Set.InjOn.ncard_image, Set.ncard_prod]
  rintro ⟨F, G⟩ ⟨hF, hG⟩ ⟨F', G'⟩ - h
  simpa using (Set.prod_eq_prod_iff_of_nonempty (hF.2.prod hG.2)).1 h

/-! ### The complete flags of a polytope and of its facets -/

/-- The complete flags of a nonempty face `F` of `P` are as many as the complete flags of the
interval of the faces of `P` from `∅` to `F`. -/
private theorem IsPolytope.numFlags_coe_eq (hP : IsPolytope P) {F : Face P}
    (hF : (F : Set V).Nonempty) :
    numFlags (F : Set V) = (Order.rankFlags faceRank (⊥ : Face P) F).ncard := by
  let f : Face (F : Set V) ↪o Face P :=
    OrderEmbedding.ofMapLEIff (fun X ↦ ⟨X, F.2.trans X.2 hP⟩) fun _ _ ↦ Iff.rfl
  have hbot : f ⊥ = ⊥ := Subtype.ext (Face.coe_bot.trans Face.coe_bot.symm)
  have htop : f ⊤ = F := Subtype.ext Face.coe_top
  have hrange : Set.Icc (f ⊥) (f ⊤) ⊆ Set.range f := by
    rw [htop]
    exact fun X hX ↦ ⟨⟨X, (X.2.isFace_iff_subset F.2.subset).2 hX.2⟩, rfl⟩
  have hcard := Order.ncard_rankFlags_map (rk := faceRank) (rk' := faceRank) f
    (fun X ↦ faceRank_congr rfl) hrange
  rw [numFlags_eq_ncard_rankFlags hF, ← hcard, hbot, htop]

/-- The number of the complete flags of a polytope of positive dimension is the sum of the numbers
of the complete flags of its facets. -/
theorem IsPolytope.numFlags_eq_finsum (hP : IsPolytope P) (hdim : 0 < polytopeDim P) :
    numFlags P =
      ∑ᶠ F ∈ {F | IsFace P F ∧ F.Nonempty ∧ polytopeDim F + 1 = polytopeDim P}, numFlags F := by
  have hfin := hP.finite_face
  have htop := faceRank_top hP.nonempty
  rw [numFlags_eq_ncard_rankFlags hP.nonempty, Order.ncard_rankFlags_eq_finsum
    (by rw [htop, faceRank_bot]; lia) (Order.finite_rankFlags _ _ _)]
  have hne {F : Face P} (hF : faceRank F + 1 = faceRank (⊤ : Face P)) : (F : Set V).Nonempty :=
    Face.nonempty_iff_ne_bot.2 fun h ↦ by rw [h, faceRank_bot] at hF; lia
  refine finsum_mem_eq_of_bijOn Subtype.val ⟨fun F ⟨_, hF⟩ ↦ ?_, Subtype.val_injective.injOn,
    fun F ⟨hF, hF₀, hrk⟩ ↦ ?_⟩ fun F hF ↦ (hP.numFlags_coe_eq (hne hF.2)).symm
  · have hrk := hF
    rw [htop, faceRank_of_nonempty (hne hF)] at hrk
    exact ⟨F.2, hne hF, by lia⟩
  · refine ⟨⟨F, hF⟩, ⟨lt_top_iff_ne_top.2 fun h ↦ ?_, ?_⟩, rfl⟩
    · have hFP : F = P := (congrArg Subtype.val h).trans Face.coe_top
      rw [hFP] at hrk
      lia
    · rw [htop, faceRank_of_nonempty hF₀, hrk]

/-! ### Interleaving two graded chains

A complete flag of `P ×ˢ Q` moves one of the two factors at each step. The lemmas of this section
count such sequences for two partial orders. -/

section GradedChains

variable {α β : Type*} [PartialOrder α] [PartialOrder β] {rk : α → ℕ} {rk' : β → ℕ} {s : Set α}
  {t : Set β} {a : α} {C : ℕ → α}

/-- The monotone sequences `C` in `s` that go up from rank `0` to the rank of `a` by one at each
step, reach `a` there, and keep this rank from then on. -/
private def gradedChains (rk : α → ℕ) (s : Set α) (a : α) : Set (ℕ → α) :=
  {C | Monotone C ∧ (∀ i, C i ∈ s ∧ rk (C i) = min i (rk a)) ∧ C (rk a) = a}

/-- Where the rank is strictly monotone, two comparable elements of the same rank are equal. -/
private theorem eq_of_le_of_rk_eq (hrk : StrictMonoOn rk s) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) (h : rk x = rk y) : x = y :=
  hxy.eq_of_not_lt fun hlt ↦ (hrk hx hy hlt).ne h

/-- A graded chain is constant from the rank of its last element on. -/
private theorem apply_min_of_mem_gradedChains (hrk : StrictMonoOn rk s)
    (hC : C ∈ gradedChains rk s a) (i : ℕ) : C (min i (rk a)) = C i :=
  eq_of_le_of_rk_eq hrk (hC.2.1 _).1 (hC.2.1 _).1 (hC.1 (min_le_left _ _))
    (by rw [(hC.2.1 _).2, (hC.2.1 _).2, min_assoc, min_self])

/-- A sequence of natural numbers that starts at `0` and goes up by at most one at each step takes
each value below one of its values. -/
private theorem exists_apply_eq_of_le {f : ℕ → ℕ} (h0 : f 0 = 0) (hf : ∀ i, f (i + 1) ≤ f i + 1)
    {k N : ℕ} (hk : k ≤ f N) : ∃ i, f i = k := by
  induction N with
  | zero => exact ⟨0, by lia⟩
  | succ N ih =>
    obtain h | h := le_or_gt k (f N)
    · exact ih h
    · exact ⟨N + 1, by have hN := hf N; lia⟩

/-- A monotone sequence `x` whose rank goes up by at most one at each step, from `0` to the rank of
`a`, becomes a graded chain when its repetitions are left out. -/
private theorem exists_mem_gradedChains (hrk : StrictMonoOn rk s) {x : ℕ → α} (hx : Monotone x)
    (hs : ∀ i, x i ∈ s) (h0 : rk (x 0) = 0) (hstep : ∀ i, rk (x (i + 1)) ≤ rk (x i) + 1) {N : ℕ}
    (hN : x N = a) (hle : ∀ i, rk (x i) ≤ rk a) :
    ∃ C ∈ gradedChains rk s a, ∀ i, C (rk (x i)) = x i := by
  have key {i j : ℕ} (h : rk (x i) ≤ rk (x j)) : x i ≤ x j := by
    obtain hij | hji := le_total i j
    · exact hx hij
    · exact (eq_of_le_of_rk_eq hrk (hs j) (hs i) (hx hji)
        ((hrk.monotoneOn (hs j) (hs i) (hx hji)).antisymm h)).ge
  have hex (k : ℕ) : ∃ i, rk (x i) = min k (rk a) :=
    exists_apply_eq_of_le (f := fun i ↦ rk (x i)) h0 hstep (N := N) (by simp [hN])
  choose j hj using hex
  have hC (i : ℕ) : x (j (rk (x i))) = x i := by
    have h := hj (rk (x i))
    rw [min_eq_left (hle i)] at h
    exact (key h.le).antisymm (key h.ge)
  refine ⟨fun k ↦ x (j k), ⟨fun k l hkl ↦ key ?_, fun k ↦ ⟨hs _, hj k⟩, ?_⟩, hC⟩
  · rw [hj, hj]
    exact min_le_min_right _ hkl
  · simpa [hN] using hC N

/-- Among the first `i` numbers there are at most `m` elements of an `m`-element subset `S` of
`{0, ..., m + n - 1}`, and at most `n` numbers below `m + n` that are not in `S`. -/
private theorem count_mem_le_and_le {m n : ℕ} {S : Finset ℕ}
    (hS : S ∈ Finset.powersetCard m (Finset.range (m + n))) (i : ℕ) :
    Nat.count (· ∈ S) i ≤ m ∧ min i (m + n) ≤ Nat.count (· ∈ S) i + n := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hS
  have htop : Nat.count (· ∈ S) (m + n) = m := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
      hcard]
  constructor
  · rw [Nat.count_eq_card_filter_range, Finset.filter_mem_eq_inter, ← hcard]
    exact Finset.card_le_card Finset.inter_subset_right
  · obtain h | h := le_total (m + n) i
    · have hmono := Nat.count_monotone (· ∈ S) h
      lia
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have hle := Nat.count_le (p := fun j ↦ i + j ∈ S) (n := k)
      rw [hk, Nat.count_add] at htop
      lia

/-- The interleaving of a chain `C` in `α` with a chain `D` in `β`: at the steps in `S` the first
moves, at the other steps the second. -/
private def interleave (S : Finset ℕ) (C : ℕ → α) (D : ℕ → β) (i : ℕ) : α × β :=
  (C (Nat.count (· ∈ S) i), D (i - Nat.count (· ∈ S) i))

/-- An interleaving of two graded chains is a graded chain of the product. -/
private theorem interleave_mem_gradedChains {b : β} {S : Finset ℕ} {D : ℕ → β}
    (hS : S ∈ Finset.powersetCard (rk a) (Finset.range (rk a + rk' b)))
    (hC : C ∈ gradedChains rk s a) (hD : D ∈ gradedChains rk' t b) :
    interleave S C D ∈ gradedChains (fun p : α × β ↦ rk p.1 + rk' p.2) (s ×ˢ t) (a, b) := by
  have hcount := count_mem_le_and_le hS
  refine ⟨monotone_nat_of_le_succ fun i ↦ ⟨hC.1 (Nat.count_monotone _ i.le_succ), hD.1 ?_⟩,
    fun i ↦ ⟨⟨(hC.2.1 _).1, (hD.2.1 _).1⟩, ?_⟩, ?_⟩
  · have h := Nat.count_succ (· ∈ S) i
    split_ifs at h <;> lia
  · have hi := hcount i
    have hle := Nat.count_le (p := (· ∈ S)) (n := i)
    simp only [interleave, (hC.2.1 _).2, (hD.2.1 _).2]
    lia
  · have hi := hcount (rk a + rk' b)
    have htop : Nat.count (· ∈ S) (rk a + rk' b) = rk a := by lia
    simp [interleave, htop, hC.2.2, hD.2.2]

/-- An interleaving of two graded chains determines both chains and the steps of the first. -/
private theorem eq_and_eq_and_eq_of_interleave_eq (hs : StrictMonoOn rk s)
    (ht : StrictMonoOn rk' t) {b : β} {S S' : Finset ℕ} {C' : ℕ → α} {D D' : ℕ → β}
    (hS : S ∈ Finset.powersetCard (rk a) (Finset.range (rk a + rk' b)))
    (hS' : S' ∈ Finset.powersetCard (rk a) (Finset.range (rk a + rk' b)))
    (hC : C ∈ gradedChains rk s a) (hC' : C' ∈ gradedChains rk s a)
    (hD : D ∈ gradedChains rk' t b) (hD' : D' ∈ gradedChains rk' t b)
    (h : interleave S C D = interleave S' C' D') : S = S' ∧ C = C' ∧ D = D' := by
  have hcount := count_mem_le_and_le hS
  have hfst (i : ℕ) : C (Nat.count (· ∈ S) i) = C' (Nat.count (· ∈ S') i) :=
    congrArg Prod.fst (congrFun h i)
  have hsnd (i : ℕ) : D (i - Nat.count (· ∈ S) i) = D' (i - Nat.count (· ∈ S') i) :=
    congrArg Prod.snd (congrFun h i)
  have heq (i : ℕ) : Nat.count (· ∈ S) i = Nat.count (· ∈ S') i := by
    have hi := congrArg rk (hfst i)
    have hle := hcount i
    have hle' := count_mem_le_and_le hS' i
    rw [(hC.2.1 _).2, (hC'.2.1 _).2] at hi
    lia
  obtain rfl : S = S' := Finset.ext fun i ↦ by
    rw [← Nat.count_lt_count_succ_iff (p := (· ∈ S)), heq, heq, Nat.count_lt_count_succ_iff]
  have htop := hcount (rk a + rk' b)
  refine ⟨rfl, funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_apply_eq_of_le (Nat.count_zero (· ∈ S))
      (fun i ↦ by rw [Nat.count_succ]; split_ifs <;> lia) (k := min k (rk a)) (N := rk a + rk' b)
      (by lia)
    rw [← apply_min_of_mem_gradedChains hs hC, ← apply_min_of_mem_gradedChains hs hC', ← hi, hfst]
  · obtain ⟨i, hi⟩ := exists_apply_eq_of_le (f := fun i ↦ i - Nat.count (· ∈ S) i) (by simp)
      (fun i ↦ by have h := Nat.count_monotone (· ∈ S) i.le_succ; lia)
      (k := min k (rk' b)) (N := rk a + rk' b) (by lia)
    rw [← apply_min_of_mem_gradedChains ht hD, ← apply_min_of_mem_gradedChains ht hD', ← hi, hsnd]

/-- Every graded chain of the product is an interleaving of two graded chains. -/
private theorem exists_interleave_eq (hs : StrictMonoOn rk s) (ht : StrictMonoOn rk' t) {b : β}
    {H : ℕ → α × β}
    (hH : H ∈ gradedChains (fun p : α × β ↦ rk p.1 + rk' p.2) (s ×ˢ t) (a, b)) :
    ∃ S ∈ Finset.powersetCard (rk a) (Finset.range (rk a + rk' b)), ∃ C ∈ gradedChains rk s a,
      ∃ D ∈ gradedChains rk' t b, interleave S C D = H := by
  obtain ⟨hmono, hH, htop⟩ := hH
  dsimp only at hH htop
  have hr {i j : ℕ} (hij : i ≤ j) : rk (H i).1 ≤ rk (H j).1 :=
    hs.monotoneOn (hH i).1.1 (hH j).1.1 (hmono hij).1
  have hq {i j : ℕ} (hij : i ≤ j) : rk' (H i).2 ≤ rk' (H j).2 :=
    ht.monotoneOn (hH i).1.2 (hH j).1.2 (hmono hij).2
  have hle (i : ℕ) : rk (H i).1 ≤ rk a ∧ rk' (H i).2 ≤ rk' b := by
    have hsum := (hH i).2
    obtain h | h := le_total i (rk a + rk' b)
    · have h1 := hr h
      have h2 := hq h
      rw [htop] at h1 h2
      exact ⟨h1, h2⟩
    · have h1 := hr h
      have h2 := hq h
      rw [htop] at h1 h2
      lia
  obtain ⟨C, hC, hCH⟩ := exists_mem_gradedChains hs (x := fun i ↦ (H i).1)
    (fun _ _ h ↦ (hmono h).1) (fun i ↦ (hH i).1.1) (by have h := (hH 0).2; lia)
    (fun i ↦ by have h := (hH i).2; have h' := (hH (i + 1)).2; have h2 := hq i.le_succ; lia)
    (congrArg Prod.fst htop) fun i ↦ (hle i).1
  obtain ⟨D, hD, hDH⟩ := exists_mem_gradedChains ht (x := fun i ↦ (H i).2)
    (fun _ _ h ↦ (hmono h).2) (fun i ↦ (hH i).1.2) (by have h := (hH 0).2; lia)
    (fun i ↦ by have h := (hH i).2; have h' := (hH (i + 1)).2; have h1 := hr i.le_succ; lia)
    (congrArg Prod.snd htop) fun i ↦ (hle i).2
  let S := {i ∈ Finset.range (rk a + rk' b) | rk (H i).1 < rk (H (i + 1)).1}
  have hcount (i : ℕ) : Nat.count (· ∈ S) i = rk (H i).1 := by
    induction i with
    | zero =>
      have h := (hH 0).2
      rw [Nat.count_zero]
      lia
    | succ i ih =>
      have h := (hH i).2
      have h' := (hH (i + 1)).2
      have h1 := hr i.le_succ
      have h2 := hq i.le_succ
      rw [Nat.count_succ, ih]
      simp only [S, Finset.mem_filter, Finset.mem_range]
      split_ifs <;> lia
  refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩, C, hC, D, hD,
    funext fun i ↦ Prod.ext ?_ ?_⟩
  · have h := hcount (rk a + rk' b)
    rwa [htop, Nat.count_eq_card_filter_range, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at h
  · simp [interleave, hcount, hCH]
  · have h := (hH i).2
    have hi := hle i
    simp only [interleave, hcount]
    rw [← hDH, ← apply_min_of_mem_gradedChains ht hD]
    congr 1
    lia

/-- The graded chains of a product are counted by the steps at which the first factor moves, and
the graded chains of the two factors. -/
private theorem ncard_gradedChains_prod (hs : StrictMonoOn rk s) (ht : StrictMonoOn rk' t) (a : α)
    (b : β) :
    (gradedChains (fun p : α × β ↦ rk p.1 + rk' p.2) (s ×ˢ t) (a, b)).ncard =
      (rk a + rk' b).choose (rk a) *
        ((gradedChains rk s a).ncard * (gradedChains rk' t b).ncard) := by
  have hbij : Set.BijOn (fun p : Finset ℕ × (ℕ → α) × (ℕ → β) ↦ interleave p.1 p.2.1 p.2.2)
      (↑(Finset.powersetCard (rk a) (Finset.range (rk a + rk' b))) ×ˢ
        (gradedChains rk s a ×ˢ gradedChains rk' t b))
      (gradedChains (fun p : α × β ↦ rk p.1 + rk' p.2) (s ×ˢ t) (a, b)) := by
    refine ⟨fun p ⟨hS, hC, hD⟩ ↦ interleave_mem_gradedChains hS hC hD,
      fun p ⟨hS, hC, hD⟩ p' ⟨hS', hC', hD'⟩ h ↦ ?_, fun H hH ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := eq_and_eq_and_eq_of_interleave_eq hs ht hS hS' hC hC' hD hD' h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · obtain ⟨S, hS, C, hC, D, hD, h⟩ := exists_interleave_eq hs ht hH
      exact ⟨(S, C, D), ⟨hS, hC, hD⟩, h⟩
  rw [← hbij.ncard_eq, Set.ncard_prod, Set.ncard_prod, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_range]

end GradedChains

/-! ### The number of flags of a product -/

/-- The dimension is strictly monotone on the nonempty faces of a set whose affine hull has finite
dimension. -/
private theorem strictMonoOn_polytopeDim (P : Set V) [FiniteDimensional ℝ (vectorSpan ℝ P)] :
    StrictMonoOn polytopeDim {F | IsFace P F ∧ F.Nonempty} := by
  intro F hF G hG hFG
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ G) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hG.1.subset)
  exact hF.1.polytopeDim_lt hF.2 hFG hG.1.subset

/-- The complete flags of `P` are the graded chains of its nonempty faces that end at `P`. -/
private theorem numFlags_eq_ncard_gradedChains (P : Set V)
    [FiniteDimensional ℝ (vectorSpan ℝ P)] :
    numFlags P = (gradedChains polytopeDim {F | IsFace P F ∧ F.Nonempty} P).ncard := by
  have hrk := strictMonoOn_polytopeDim P
  suffices h : Set.BijOn (fun (C : ℕ → Set V) (i : Fin (polytopeDim P + 1)) ↦ C i)
      (gradedChains polytopeDim {F | IsFace P F ∧ F.Nonempty} P) (completeFlags P) by
    rw [numFlags_eq_ncard_completeFlags, h.ncard_eq]
  refine ⟨fun C hC ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_, hC.2.2⟩,
    fun C hC C' hC' h ↦ funext fun k ↦ ?_, fun F ⟨hF, hmono, hlast⟩ ↦ ?_⟩
  · exact ⟨(hC.2.1 i).1.1, (hC.2.1 i).1.2, (hC.2.1 i).2.trans (by lia)⟩
  · refine (hC.1 (Fin.le_def.1 hij.le)).lt_of_ne fun h ↦ ?_
    have hdim := congrArg polytopeDim h
    rw [(hC.2.1 _).2, (hC.2.1 _).2] at hdim
    lia
  · rw [← apply_min_of_mem_gradedChains hrk hC, ← apply_min_of_mem_gradedChains hrk hC']
    exact congrFun h ⟨min k (polytopeDim P), by lia⟩
  · refine ⟨fun k ↦ F ⟨min k (polytopeDim P), by lia⟩, ⟨fun k l hkl ↦ hmono.monotone
      (Fin.mk_le_mk.2 (min_le_min_right _ hkl)), fun k ↦ ⟨⟨(hF _).1, (hF _).2.1⟩, (hF _).2.2⟩, ?_⟩,
      funext fun i ↦ congrArg F (Fin.ext (by dsimp only; lia))⟩
    exact (congrArg F (Fin.ext (min_self _))).trans hlast

/-- The graded chains of the nonempty faces of `P ×ˢ Q` are the products of the terms of those of
pairs of nonempty faces. -/
private theorem bijOn_gradedChains_prod [FiniteDimensional ℝ (vectorSpan ℝ P)]
    [FiniteDimensional ℝ (vectorSpan ℝ Q)] (hP : P.Nonempty) (hQ : Q.Nonempty) :
    Set.BijOn (fun (H : ℕ → Set V × Set W) i ↦ (H i).1 ×ˢ (H i).2)
      (gradedChains (fun p ↦ polytopeDim p.1 + polytopeDim p.2)
        ({F | IsFace P F ∧ F.Nonempty} ×ˢ {G | IsFace Q G ∧ G.Nonempty}) (P, Q))
      (gradedChains polytopeDim {H | IsFace (P ×ˢ Q) H ∧ H.Nonempty} (P ×ˢ Q)) := by
  have hdim {F : Set V} {G : Set W} (hF : IsFace P F) (hG : IsFace Q G) (hne : (F ×ˢ G).Nonempty) :
      polytopeDim (F ×ˢ G) = polytopeDim F + polytopeDim G := by
    have hfinF : FiniteDimensional ℝ (vectorSpan ℝ F) :=
      Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hF.subset)
    have hfinG : FiniteDimensional ℝ (vectorSpan ℝ G) :=
      Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hG.subset)
    exact polytopeDim_prod hne.fst hne.snd
  have htop := hdim (isFace_self P) (isFace_self Q) (hP.prod hQ)
  refine ⟨fun H ⟨hmono, hH, hlast⟩ ↦ ⟨fun i j hij ↦ Set.prod_mono (hmono hij).1 (hmono hij).2,
    fun i ↦ ?_, ?_⟩, fun H hH H' _ h ↦ funext fun i ↦ ?_, fun K ⟨hmono, hK, hlast⟩ ↦ ?_⟩
  · obtain ⟨⟨hF, hG⟩, hrk⟩ := hH i
    have hne := hF.2.prod hG.2
    exact ⟨⟨hF.1.prod hG.1, hne⟩, by rwa [hdim hF.1 hG.1 hne, htop]⟩
  · dsimp only at hlast ⊢
    rw [htop, hlast]
  · exact Prod.ext_iff.2 ((Set.prod_eq_prod_iff_of_nonempty
      ((hH.2.1 i).1.1.2.prod (hH.2.1 i).1.2.2)).1 (congrFun h i))
  · choose F G hF hG hFG using fun i ↦ isFace_prod_iff.1 (hK i).1.1
    have hne (i : ℕ) : (F i ×ˢ G i).Nonempty := hFG i ▸ (hK i).1.2
    refine ⟨fun i ↦ (F i, G i), ⟨fun i j hij ↦ ?_, fun i ↦
      ⟨⟨⟨hF i, (hne i).fst⟩, hG i, (hne i).snd⟩, ?_⟩, ?_⟩, funext fun i ↦ (hFG i).symm⟩
    · exact (Set.prod_subset_prod_iff' (hne i)).1 (hFG i ▸ hFG j ▸ hmono hij)
    · dsimp only
      rw [← hdim (hF i) (hG i) (hne i), ← hFG, (hK i).2, htop]
    · rw [htop, hFG] at hlast
      exact Prod.ext_iff.2 ((Set.prod_eq_prod_iff_of_nonempty (hne _)).1 hlast)

/-- The number of the complete flags of a product, for two sets whose affine hulls have finite
dimension: a flag of `P ×ˢ Q` is a flag of `P` and a flag of `Q` whose steps are interleaved. (If
one of the sets has infinitely many complete flags, both sides are `0` by the convention of
`Set.ncard`.) -/
theorem numFlags_prod (P : Set V) (Q : Set W) [FiniteDimensional ℝ (vectorSpan ℝ P)]
    [FiniteDimensional ℝ (vectorSpan ℝ Q)] :
    numFlags (P ×ˢ Q) =
      (polytopeDim P + polytopeDim Q).choose (polytopeDim P) * (numFlags P * numFlags Q) := by
  obtain rfl | hP := P.eq_empty_or_nonempty
  · simp
  obtain rfl | hQ := Q.eq_empty_or_nonempty
  · simp
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ (P ×ˢ Q)) := by
    rw [vectorSpan_prod_eq hP hQ]
    exact .equiv (Submodule.prodEquiv _ _).symm
  rw [numFlags_eq_ncard_gradedChains, numFlags_eq_ncard_gradedChains P,
    numFlags_eq_ncard_gradedChains Q, ← (bijOn_gradedChains_prod hP hQ).ncard_eq,
    ncard_gradedChains_prod (strictMonoOn_polytopeDim P) (strictMonoOn_polytopeDim Q)]

/-- For two sets whose affine hulls have finite dimension, the number of the complete flags divided
by the factorial of the dimension multiplies under Cartesian products. -/
theorem numFlags_prod_div_factorial (P : Set V) (Q : Set W) [FiniteDimensional ℝ (vectorSpan ℝ P)]
    [FiniteDimensional ℝ (vectorSpan ℝ Q)] :
    (numFlags (P ×ˢ Q) : ℝ) / ((polytopeDim P + polytopeDim Q)! : ℝ) =
      (numFlags P : ℝ) / ((polytopeDim P)! : ℝ) *
        ((numFlags Q : ℝ) / ((polytopeDim Q)! : ℝ)) := by
  have hchoose : (0 : ℝ) < (polytopeDim P + polytopeDim Q).choose (polytopeDim Q) :=
    mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  rw [numFlags_prod, Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial]
  push_cast
  field_simp

/-- Bondarenko and Poliakova, proof of Theorem 1, p. 5: `F(P) / d!` multiplies under Cartesian
products. As in the source, the steps of two flags after the initial vertex are interleaved. -/
theorem IsPolytope.numFlags_prod_div_factorial (hP : IsPolytope P) (hQ : IsPolytope Q) :
    (numFlags (P ×ˢ Q) : ℝ) / ((polytopeDim P + polytopeDim Q)! : ℝ) =
      (numFlags P : ℝ) / ((polytopeDim P)! : ℝ) *
        ((numFlags Q : ℝ) / ((polytopeDim Q)! : ℝ)) := by
  have hfinP := hP.finiteDimensional_vectorSpan_of_subset subset_rfl
  have hfinQ := hQ.finiteDimensional_vectorSpan_of_subset subset_rfl
  exact Convex.numFlags_prod_div_factorial P Q

end Convex
