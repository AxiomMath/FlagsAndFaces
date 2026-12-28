module

public import Mathlib.Analysis.Convex.Basic

/-!
# The difference set of a symmetric convex set

## Main statements

* `Convex.sub_self_eq_two_smul`: if `s` is convex and `s = -s`, then `s - s = 2 • s`.
-/

public section

open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E}

/-- The difference set of a convex set `s` that is symmetric about the origin is `2 • s`. -/
theorem Convex.sub_self_eq_two_smul (hs : Convex 𝕜 s) (hsymm : ∀ x ∈ s, -x ∈ s) :
    s - s = (2 : 𝕜) • s := by
  have hneg : -s = s :=
    Set.Subset.antisymm (fun x hx ↦ by simpa using hsymm _ hx) fun x hx ↦ hsymm x hx
  rw [sub_eq_add_neg, hneg, ← one_add_one_eq_two, hs.add_smul zero_le_one zero_le_one, one_smul]
