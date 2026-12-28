module

public import Challenge.FlagsAndFaces
public import Mathlib.Analysis.Convex.Exposed
import FlagsFaces.Geometry.Convex.Polytope.Face
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Faces and exposed subsets

A face in the sense of `Convex.IsFace` is given by any linear functional, an exposed subset in the
sense of Mathlib's `IsExposed` by a continuous one. In a Hausdorff topological vector space of
finite dimension every linear functional is continuous, and the two notions agree.

## Main statements

* `IsExposed.isFace`: an exposed subset is a face.
* `Convex.isFace_iff_isExposed`: in finite dimension the faces are the exposed subsets.
-/

public section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {P F : Set V}

/-- An exposed subset of `P` is a face of `P`. -/
theorem IsExposed.isFace (hF : IsExposed ℝ P F) : Convex.IsFace P F := by
  obtain rfl | hne := F.eq_empty_or_nonempty
  · exact Convex.isFace_empty P
  obtain ⟨l, rfl⟩ := hF hne
  exact Convex.isFace_setOfPred_forall_le P l.toLinearMap

/-- In a Hausdorff topological vector space of finite dimension the faces of `P` are its exposed
subsets. -/
theorem Convex.isFace_iff_isExposed [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] : IsFace P F ↔ IsExposed ℝ P F := by
  refine ⟨fun hF hne ↦ ?_, IsExposed.isFace⟩
  obtain ⟨l, hl⟩ := hF.exists_eq_setOfPred hne
  exact ⟨l.toContinuousLinearMap, by simpa using hl⟩
