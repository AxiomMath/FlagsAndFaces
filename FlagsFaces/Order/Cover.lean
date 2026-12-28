module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Cover
public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Bounds.Basic

/-!
# Covers under strictly monotone functions, and bounds of pairs

A strictly monotone function reflects covers between comparable elements. This applies to a rank
function on an order, often one to `ℕ`, and needs no `GradeOrder` instance.

Let `b` cover `a`, and let `c` lie above `a` but not above `b`. If `b` and `c` have a greatest lower
bound at all, then `a` is one. This file states this fact and its dual in a preorder, where such a
bound is unique only up to equivalence.

## Main statements

* `StrictMono.covBy_of_apply_covBy_apply`: if `f` is strictly monotone, `a ≤ b` and `f a ⋖ f b`,
  then `a ⋖ b`.
* `CovBy.isGLB_pair`: if `a ⋖ b`, `a ≤ c` and `¬ b ≤ c`, and `b` and `c` have a greatest lower
  bound, then `a` is a greatest lower bound of `b` and `c`.
* `CovBy.isLUB_pair`: the dual statement on least upper bounds.
-/

public section

/-- A strictly monotone function reflects covers between comparable elements. For a function to `ℕ`,
`Nat.covBy_iff_add_one_eq` turns the hypothesis `h` into `f a + 1 = f b`. See `CovBy.of_image` for
order embeddings, where `a ≤ b` follows from `h`, and `covBy_iff_lt_covBy_grade` for the function
`grade` of a graded order, where the converse holds too. -/
theorem StrictMono.covBy_of_apply_covBy_apply {α β : Type*} [PartialOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) {a b : α} (hab : a ≤ b) (h : f a ⋖ f b) : a ⋖ b :=
  ⟨hab.lt_of_ne fun h' ↦ h.ne (congrArg f h'), fun _ hac hcb ↦ h.2 (hf hac) (hf hcb)⟩

variable {α : Type*} [Preorder α] {a b c : α}

/-- If `b` covers `a`, and `c` lies above `a` but not above `b`, then `a` is a greatest lower
bound of `b` and `c`, provided that they have one. -/
@[to_dual /-- If `a` covers `b`, and `c` lies below `a` but not below `b`, then `a` is a least
upper bound of `b` and `c`, provided that they have one. -/]
theorem CovBy.isGLB_pair (hab : a ⋖ b) (hac : a ≤ c) (hbc : ¬ b ≤ c)
    (h : ∃ e, IsGLB {b, c} e) : IsGLB {b, c} a := by
  obtain ⟨e, he⟩ := h
  have hae : a ≤ e := he.2 (by simp [hab.le, hac])
  have heb : e < b :=
    (he.1 (by simp)).lt_of_not_ge fun hbe ↦ hbc (hbe.trans (he.1 (by simp)))
  have hea : e ≤ a := by_contra fun hea ↦ hab.2 (hae.lt_of_not_ge hea) heb
  exact ⟨by simp [hab.le, hac], fun v hv ↦ (he.2 hv).trans hea⟩
