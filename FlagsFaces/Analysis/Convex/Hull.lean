module

public import Mathlib.Analysis.Convex.Hull

/-!
# The direction of a convex hull

This file supplements `Mathlib/Analysis/Convex/Hull.lean`.

## Main statements

* `vectorSpan_convexHull`: a set and its convex hull have the same direction.
-/

public section

/-- The convex hull of `s` has the same `vectorSpan` as `s`. This is the counterpart of
`affineSpan_convexHull` for directions. -/
@[simp]
theorem vectorSpan_convexHull {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (s : Set E) :
    vectorSpan 𝕜 (convexHull 𝕜 s) = vectorSpan 𝕜 s := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
