module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.RelClasses
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Minimal

/-!
# Least upper bounds from greatest lower bounds in finite orders

In a finite preorder in which any two elements have a greatest lower bound, every set that is
bounded above has a least upper bound: a minimal upper bound lies below every other upper bound,
since a greatest lower bound of the two is again an upper bound. Only the well-foundedness of `<`
is used, which holds in every finite preorder.

## Main statements

* `BddAbove.exists_isLUB_of_isGLB_pair`: the statement above; its dual is
  `BddBelow.exists_isGLB_of_isLUB_pair`.
* `exists_isLUB_pair_of_isGLB`: with a greatest element, any two elements have a least upper bound;
  its dual is `exists_isGLB_pair_of_isLUB`.
-/

public section

variable {α : Type*} [Preorder α]

/-- If `<` is well-founded, as in a finite order, and any two elements have a greatest lower bound,
then every set that is bounded above has a least upper bound. -/
@[to_dual /-- If `>` is well-founded, as in a finite order, and any two elements have a least upper
bound, then every set that is bounded below has a greatest lower bound. -/]
theorem BddAbove.exists_isLUB_of_isGLB_pair [WellFoundedLT α] {s : Set α} (hs : BddAbove s)
    (h : ∀ a b : α, ∃ c, IsGLB {a, b} c) : ∃ c, IsLUB s c := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal_of_wellFoundedLT (· ∈ upperBounds s) hs
  refine ⟨m, hm, fun n hn ↦ ?_⟩
  obtain ⟨c, hc⟩ := h m n
  have hcs : c ∈ upperBounds s := fun x hx ↦ hc.2 (by simp [hm hx, hn hx])
  exact (hmin hcs (hc.1 (by simp))).trans (hc.1 (by simp))

/-- If `<` is well-founded, as in a finite order, there is a greatest element, and any two elements
have a greatest lower bound, then any two elements have a least upper bound. -/
@[to_dual /-- If `>` is well-founded, as in a finite order, there is a least element, and any two
elements have a least upper bound, then any two elements have a greatest lower bound. -/]
theorem exists_isLUB_pair_of_isGLB [WellFoundedLT α] [OrderTop α]
    (h : ∀ a b : α, ∃ c, IsGLB {a, b} c) (a b : α) : ∃ c, IsLUB {a, b} c :=
  BddAbove.exists_isLUB_of_isGLB_pair ⟨⊤, fun _ _ ↦ le_top⟩ h
