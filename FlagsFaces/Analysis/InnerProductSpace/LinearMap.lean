module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The interior of a half-space

## Main statements

* `interior_setOfPred_le_inner`: in a real inner product space, the interior of the closed
  half-space `{x | c ≤ ⟪x, u⟫}` with `u ≠ 0` is the open half-space `{x | c < ⟪x, u⟫}`.
-/

public section

open scoped RealInnerProductSpace

/-- The interior of a closed half-space with normal vector `u ≠ 0` is the open half-space. -/
theorem interior_setOfPred_le_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) (c : ℝ) : interior {x : E | c ≤ ⟪x, u⟫} = {x | c < ⟪x, u⟫} := by
  have hne : innerSL ℝ u ≠ 0 := fun h ↦ hu (by simpa using DFunLike.congr_fun h u)
  have hopen := (innerSL ℝ u).isOpenMap_of_ne_zero hne
  simpa [Set.preimage, real_inner_comm] using
    (hopen.preimage_interior_eq_interior_preimage (innerSL ℝ u).continuous (Set.Ici c)).symm
