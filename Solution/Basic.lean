module

public import FlagsFaces.Analysis.Convex.Polytope.FlagsAndFaces
public import FlagsFaces.Analysis.Convex.Polytope.Symmetric
public import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Lower
public import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Upper
public import FlagsFaces.Geometry.Convex.Polytope.FlagAbundance
public import FlagsFaces.Geometry.Convex.Polytope.FlagBound

/-! # Satisfying the formal challenge -/

@[expose] public section

universe u

namespace FlagsFaces.Challenge

/-- **Theorem 1.** `F(P) / d! ≤ N(P) ^ 4 / (6 √3) ^ d` for every convex `d`-polytope `P`. -/
theorem flagBound : Convex.FlagBound.{u} :=
  Convex.flagBound

/-- **Corollary 1.** `N(P) ≥ (3 √3 π) ^ (d / 4) > 2.01 ^ d` for every centrally symmetric
convex `d`-polytope `P` with `d ≥ 1`. -/
theorem symmetricFaceBound : Convex.SymmetricFaceBound.{u} :=
  Convex.symmetricFaceBound

/-- **Proposition A** (cutting). -/
theorem cuttingBound : Convex.CuttingBound.{u} :=
  Convex.cuttingBound

/-- **Proposition B** (branching). -/
theorem branchingBound : Convex.BranchingBound.{u} :=
  Convex.branchingBound

/-- **Proposition C** (weighted step). -/
theorem weightedStepBound : Convex.WeightedStepBound.{u} :=
  Convex.weightedStepBound

/-- **Inequality (4).** `F(P) / (4k)! ≤ N(P) ^ 4 / D_{4k}` when `dim P + 1 = 4k`. -/
theorem quarticBound : Convex.QuarticBound.{u} :=
  Convex.quarticBound

/-- **Kuperberg's lower bound.** `vol(P) vol(P°) ≥ π ^ d / d!` for a full-dimensional
convex polytope `P = -P` in `ℝ^d`, `d ≥ 1`. -/
theorem volumeProductLowerBound : Convex.VolumeProductLowerBound :=
  Convex.volumeProductLowerBound

/-- **Winter's upper bound.** `vol(P) vol(P°) ≤ 2 ^ d F(P) / (d!) ^ 2` for a full-dimensional
convex polytope `P = -P` in `ℝ^d`, `d ≥ 1`. -/
theorem volumeProductUpperBound : Convex.VolumeProductUpperBound :=
  Convex.volumeProductUpperBound

/-- **The target.** All eight results above together. -/
theorem flagsAndFaces : FlagsAndFaces.{u} :=
  _root_.flagsAndFaces

end FlagsFaces.Challenge
