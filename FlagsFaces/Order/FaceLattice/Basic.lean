module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Cover
public import Mathlib.Order.Grade
import FlagsFaces.Order.Bounds.Finite
import FlagsFaces.Order.Cover
import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Minimal

/-!
# Graded lattices with the diamond property

The faces of a convex polytope, the empty face included, form a finite lattice, graded by
`rk X = dim X + 1`, in which every interval of rank `2` has exactly two inner elements. A graded
lattice with this last property, the diamond property, is called thin. This file defines thin
lattices as a predicate on a bounded partial order with a rank function, and states what the
counting of flags and faces uses of them.

## Main definitions

* `Order.IsThinLattice rk`: any two elements have a greatest lower bound and a least upper bound,
  `rk` is a rank function with values in `ℕ`, and intervals of rank `2` have two inner elements.
* `Order.IsThinLattice.gradeMinOrder`: the `GradeMinOrder ℕ α` whose grade is `rk`.

## Main statements

* `Order.IsThinLattice.of_isGLB`: a constructor for orders without an infinite strictly
  increasing sequence that asks neither for least upper bounds nor for the strict monotonicity of
  the rank.
* `Order.IsThinLattice.dual`: the order dual is again a thin lattice, with rank `rk ⊤ - rk x`.
* `Order.IsThinLattice.wellFoundedGT`: in a thin lattice `>` is well-founded, since the rank is
  bounded by `rk ⊤`. That `<` is well-founded is `h.rk_strictMono.wellFoundedLT`.
* `Order.IsThinLattice.isLUB_covBy`: the covers of `a` below `x` have least upper bound `x`.
* `Order.IsThinLattice.isGLB_covBy`: the elements above `a` that `b` covers have greatest lower
  bound `a`.
* `Order.IsThinLattice.exists_isGLB_isLUB`: for `a ≤ b ≤ d` some `x ≤ d` meets `b` in `a` and
  joins with `b` to `d`.

## Implementation notes

Meets and joins are given by `IsGLB` and `IsLUB`, so that the predicate applies to a partial order
that carries no `Lattice` instance, such as the faces of a polytope ordered by inclusion.

The rank is an explicit function and not the `grade` of a `GradeMinOrder ℕ α` instance. The faces of
a set are graded by their dimension only if the set is a polytope, so there is no such instance on
the type of faces; and the grade that Mathlib puts on an order dual takes its values in `ℕᵒᵈ`, not
in `ℕ`. To use Mathlib's lemmas on graded orders, write `let := h.gradeMinOrder`; the lemma
`Order.IsThinLattice.grade_eq` turns the grade into `rk`.

Finiteness is not a part of the predicate. It is an instance argument `[Finite α]` where it is
needed, and nothing on thin lattices in this file needs it.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

namespace Order

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {rk : α → ℕ}

/-- A bounded partial order with a rank function `rk` is a thin lattice: any two elements have a
greatest lower bound and a least upper bound, `rk` is strictly monotone, starts at `0` and goes up
by `1` at each cover, and every interval of rank `2` has exactly two inner elements. The face
lattice of a polytope is an example. The order may be infinite. -/
structure IsThinLattice (rk : α → ℕ) : Prop where
  /-- The least element has rank `0`. -/
  rk_bot : rk ⊥ = 0
  /-- The rank is strictly monotone. -/
  rk_strictMono : StrictMono rk
  /-- The rank goes up by `1` at each cover. -/
  rk_covBy {a b : α} : a ⋖ b → rk b = rk a + 1
  /-- Any two elements have a greatest lower bound. -/
  exists_isGLB (a b : α) : ∃ c, IsGLB {a, b} c
  /-- Any two elements have a least upper bound. -/
  exists_isLUB (a b : α) : ∃ c, IsLUB {a, b} c
  /-- The diamond property: if `b` covers `a` and `c` covers `b`, then there is exactly one other
  element between `a` and `c`. -/
  thin {a b c : α} : a ⋖ b → b ⋖ c → ∃! b', b' ≠ b ∧ a ⋖ b' ∧ b' ⋖ c

namespace IsThinLattice

/-- If there is no infinite strictly increasing sequence, as in a finite order, the least upper
bounds and the strict monotonicity of the rank need not be checked: they follow from the other
properties of a thin lattice. -/
theorem of_isGLB [WellFoundedGT α] (rk_bot : rk ⊥ = 0)
    (rk_covBy : ∀ {a b : α}, a ⋖ b → rk b = rk a + 1)
    (exists_isGLB : ∀ a b : α, ∃ c, IsGLB {a, b} c)
    (thin : ∀ {a b c : α}, a ⋖ b → b ⋖ c → ∃! b', b' ≠ b ∧ a ⋖ b' ∧ b' ⋖ c) :
    IsThinLattice rk := by
  have hmono : StrictMono rk := fun a b hab ↦ by
    induction hn : rk b using Nat.strong_induction_on generalizing b with
    | h n ih =>
      obtain ⟨c, hac, hcb⟩ := exists_le_covBy_of_lt hab
      have hlt : rk c < n := by simp [← hn, rk_covBy hcb]
      obtain rfl | hac := hac.eq_or_lt
      · exact hlt
      · exact (ih _ hlt c hac rfl).trans hlt
  have hwfLT := hmono.wellFoundedLT
  exact ⟨rk_bot, hmono, rk_covBy, exists_isGLB, exists_isLUB_pair_of_isGLB exists_isGLB, thin⟩

/-- A thin lattice is graded by its rank, in the sense of Mathlib's `GradeMinOrder`. -/
@[expose, instance_reducible]
def gradeMinOrder (h : IsThinLattice rk) : GradeMinOrder ℕ α where
  grade := rk
  grade_strictMono := h.rk_strictMono
  covBy_grade _ _ hab := Nat.covBy_iff_add_one_eq.2 (h.rk_covBy hab).symm
  isMin_grade a ha := by simp [ha.eq_bot, h.rk_bot]

/-- The grade of `Order.IsThinLattice.gradeMinOrder` is the rank. -/
theorem grade_eq (h : IsThinLattice rk) : letI := h.gradeMinOrder; grade ℕ = rk := rfl

/-- Bondarenko and Poliakova, Section 2, p. 3, "Duality": the order dual of a thin lattice is again
one, with rank `rk ⊤ - rk x`. -/
theorem dual (h : IsThinLattice rk) :
    IsThinLattice fun x : αᵒᵈ ↦ rk ⊤ - rk (OrderDual.ofDual x) := by
  have hpair (a b : αᵒᵈ) :
      OrderDual.ofDual ⁻¹' {OrderDual.ofDual a, OrderDual.ofDual b} = {a, b} := by
    ext; simp
  have hle (x : α) : rk x ≤ rk ⊤ := h.rk_strictMono.monotone le_top
  refine ⟨by simp, fun a b hab ↦ ?_, fun {a b} hab ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_,
    fun {a b c} hab hbc ↦ ?_⟩
  · have hlt := h.rk_strictMono (OrderDual.ofDual_lt_ofDual.2 hab)
    exact Nat.sub_lt_sub_left (hlt.trans_le (hle _)) hlt
  · have hrk := h.rk_covBy hab.ofDual
    have hatop := hle (OrderDual.ofDual a)
    lia
  · obtain ⟨c, hc⟩ := h.exists_isLUB (OrderDual.ofDual a) (OrderDual.ofDual b)
    exact ⟨OrderDual.toDual c, hpair a b ▸ hc.dual⟩
  · obtain ⟨c, hc⟩ := h.exists_isGLB (OrderDual.ofDual a) (OrderDual.ofDual b)
    exact ⟨OrderDual.toDual c, hpair a b ▸ hc.dual⟩
  · obtain ⟨d, ⟨hne, hcd, hda⟩, huniq⟩ := h.thin hbc.ofDual hab.ofDual
    refine ⟨OrderDual.toDual d, ⟨fun hd ↦ hne (by simp [← hd]),
      ofDual_covBy_ofDual_iff.1 (by simpa using hda),
      ofDual_covBy_ofDual_iff.1 (by simpa using hcd)⟩, fun y ⟨hyb, hay, hyc⟩ ↦ ?_⟩
    simp [← huniq _ ⟨OrderDual.ofDual.injective.ne hyb, hyc.ofDual, hay.ofDual⟩]

/-- In a thin lattice `>` is well-founded, since the rank is at most `rk ⊤`. -/
theorem wellFoundedGT (h : IsThinLattice rk) : WellFoundedGT α :=
  (wellFoundedLT_dual_iff α).1 h.dual.rk_strictMono.wellFoundedLT

/-- If `x` covers `H` and `a ≤ H`, then some cover of `a` below `x` is not below `H`. -/
private theorem exists_covBy_le_not_le (h : IsThinLattice rk) {a H x : α} (haH : a ≤ H)
    (hHx : H ⋖ x) : ∃ v, a ⋖ v ∧ v ≤ x ∧ ¬ v ≤ H := by
  have hwfLT := h.rk_strictMono.wellFoundedLT
  have hwfGT := h.wellFoundedGT
  induction H using WellFoundedLT.induction generalizing x with
  | ind H ih =>
    obtain rfl | hlt := haH.eq_or_lt
    · exact ⟨x, hHx, le_rfl, hHx.lt.not_ge⟩
    obtain ⟨G, haG, hGH⟩ := exists_le_covBy_of_lt hlt
    obtain ⟨H', ⟨hne, hGH', hH'x⟩, -⟩ := h.thin hGH hHx
    obtain ⟨v, hav, hvH', hvG⟩ := ih G hGH.lt haG hGH'
    have hH'H : ¬ H' ≤ H := fun hle ↦
      (hGH.eq_or_eq hGH'.le hle).elim hGH'.lt.ne' hne
    have hglb : IsGLB {H', H} G := hGH'.isGLB_pair hGH.le hH'H (h.exists_isGLB H' H)
    exact ⟨v, hav, hvH'.trans hH'x.le, fun hvH ↦ hvG (hglb.2 (by simp [hvH', hvH]))⟩

/-- Bondarenko and Poliakova, Section 2, p. 3: the covers of `a` that lie below a
larger element `x` span `x`, that is, `x` is their least upper bound. -/
theorem isLUB_covBy (h : IsThinLattice rk) {a x : α} (hax : a < x) :
    IsLUB {v | a ⋖ v ∧ v ≤ x} x := by
  have hwfLT := h.rk_strictMono.wellFoundedLT
  have hwfGT := h.wellFoundedGT
  refine ⟨fun v hv ↦ hv.2, fun u hu ↦ ?_⟩
  obtain ⟨w, hw⟩ := h.exists_isGLB x u
  have hwx : w ≤ x := hw.1 (by simp)
  have hcov {v : α} (hav : a ⋖ v) (hvx : v ≤ x) : v ≤ w :=
    hw.2 (by simp [hvx, hu ⟨hav, hvx⟩])
  obtain rfl | hlt := hwx.eq_or_lt
  · exact hw.1 (by simp)
  obtain ⟨H, hwH, hHx⟩ := exists_le_covBy_of_lt hlt
  obtain ⟨v₀, hav₀, hv₀x⟩ := exists_covBy_le_of_lt hax
  obtain ⟨v, hav, hvx, hvH⟩ :=
    h.exists_covBy_le_not_le ((hav₀.le.trans (hcov hav₀ hv₀x)).trans hwH) hHx
  exact absurd ((hcov hav hvx).trans hwH) hvH

/-- The elements above `a` that `b` covers have greatest lower bound `a`, for `a < b`. This is the
dual of `Order.IsThinLattice.isLUB_covBy`. -/
theorem isGLB_covBy (h : IsThinLattice rk) {a b : α} (hab : a < b) :
    IsGLB {J | a ≤ J ∧ J ⋖ b} a :=
  ⟨fun _ hJ ↦ hJ.1, fun _ hv ↦ OrderDual.toDual_le_toDual.1
    ((h.dual.isLUB_covBy (OrderDual.toDual_lt_toDual.2 hab)).2
      fun _ hJ ↦ OrderDual.le_toDual.2 (hv ⟨OrderDual.le_toDual.1 hJ.2, hJ.1.ofDual⟩))⟩

/-- Bondarenko and Poliakova, proof of Proposition A, p. 3: for `a ≤ b ≤ d` there is
`x ≤ d` whose meet with `b` is `a` and whose join with `b` is `d`. The source takes `a < b < d`; in
the cases of equality `x = d` (for `a = b`) or `x = a` (for `b = d`) will do. -/
theorem exists_isGLB_isLUB (h : IsThinLattice rk) {a b d : α} (hab : a ≤ b) (hbd : b ≤ d) :
    ∃ x ≤ d, IsGLB {x, b} a ∧ IsLUB {x, b} d := by
  have hwfGT := h.wellFoundedGT
  have ha : a ≤ d ∧ IsGLB {a, b} a :=
    ⟨hab.trans hbd, by simp [hab], fun c hc ↦ hc (by simp)⟩
  obtain ⟨x, -, ⟨hxd, hx⟩, hmax⟩ :=
    exists_maximal_ge_of_wellFoundedGT (fun x ↦ x ≤ d ∧ IsGLB {x, b} a) a ha
  refine ⟨x, hxd, hx, by simp [hxd, hbd], fun j hj ↦ ?_⟩
  have hxj : x ≤ j := hj (by simp)
  have hbj : b ≤ j := hj (by simp)
  obtain rfl | hlt := hxd.eq_or_lt
  · exact hxj
  refine (h.isLUB_covBy hlt).2 fun y ⟨hxy, hyd⟩ ↦ ?_
  by_contra hyj
  have hax : a ≤ x := hx.1 (by simp)
  refine hxy.lt.not_ge (hmax ⟨hyd, by simp [hax.trans hxy.le, hab],
    fun c hc ↦ ?_⟩ hxy.le)
  have hcy : c ≤ y := hc (by simp)
  have hcb : c ≤ b := hc (by simp)
  have hcx : c ≤ x :=
    (hxy.isGLB_pair hxj hyj (h.exists_isGLB y j)).2 (by simp [hcy, hcb.trans hbj])
  exact hx.2 (by simp [hcx, hcb])

end IsThinLattice

end Order
