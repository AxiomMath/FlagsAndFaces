module

public import Challenge.FlagsAndFaces
import FlagsFaces.Analysis.Convex.Polytope.Symmetric
import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Lower
import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Upper
import FlagsFaces.Geometry.Convex.Polytope.FlagAbundance
import FlagsFaces.Geometry.Convex.Polytope.FlagBound

/-!
# Flags and faces of convex polytopes: the main statement

## Main statements

* `flagsAndFaces_iff`: the target is the conjunction of its eight theorems.
* `flagsAndFaces`: the results of the source together, as the eight theorems of the target.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

universe u

/-- The target `FlagsAndFaces` is the conjunction of its eight theorems. -/
theorem flagsAndFaces_iff : FlagsAndFaces.{u} ↔
    Convex.FlagBound.{u} ∧ Convex.SymmetricFaceBound.{u} ∧ Convex.CuttingBound.{u} ∧
      Convex.BranchingBound.{u} ∧ Convex.WeightedStepBound.{u} ∧ Convex.QuarticBound.{u} ∧
      Convex.VolumeProductLowerBound ∧ Convex.VolumeProductUpperBound := Iff.rfl

/-- The results of Bondarenko and Poliakova together: Theorem 1 (p. 1), Corollary 1 (p. 2),
Propositions A and B and inequality (4) (p. 3), Proposition C (p. 4), and the two inequalities for
the volume product that the proof of Corollary 1 quotes (p. 2). -/
theorem flagsAndFaces : FlagsAndFaces.{u} :=
  flagsAndFaces_iff.2
    ⟨Convex.flagBound, Convex.symmetricFaceBound, Convex.cuttingBound, Convex.branchingBound,
      Convex.weightedStepBound, Convex.quarticBound, Convex.volumeProductLowerBound,
      Convex.volumeProductUpperBound⟩
