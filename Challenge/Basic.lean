module

public import Challenge.FlagsAndFaces

/-! # The formal challenge file

The results of A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*,
stated with `sorry` over the human-written definitions of `Challenge.FlagsAndFaces`.
-/

@[expose] public section

universe u

namespace FlagsFaces.Challenge

/-- **Theorem 1.** `F(P) / d! ≤ N(P) ^ 4 / (6 √3) ^ d` for every convex `d`-polytope `P`. -/
theorem flagBound : Convex.FlagBound.{u} :=
  sorry

/-- **Corollary 1.** `N(P) ≥ (3 √3 π) ^ (d / 4) > 2.01 ^ d` for every centrally symmetric
convex `d`-polytope `P` with `d ≥ 1`. -/
theorem symmetricFaceBound : Convex.SymmetricFaceBound.{u} :=
  sorry

/-- **Proposition A** (cutting). -/
theorem cuttingBound : Convex.CuttingBound.{u} :=
  sorry

/-- **Proposition B** (branching). -/
theorem branchingBound : Convex.BranchingBound.{u} :=
  sorry

/-- **Proposition C** (weighted step). -/
theorem weightedStepBound : Convex.WeightedStepBound.{u} :=
  sorry

/-- **Inequality (4).** `F(P) / (4k)! ≤ N(P) ^ 4 / D_{4k}` when `dim P + 1 = 4k`. -/
theorem quarticBound : Convex.QuarticBound.{u} :=
  sorry

/-- **Kuperberg's lower bound.** `vol(P) vol(P°) ≥ π ^ d / d!` for a full-dimensional
convex polytope `P = -P` in `ℝ^d`, `d ≥ 1`. -/
theorem volumeProductLowerBound : Convex.VolumeProductLowerBound :=
  sorry

/-- **Winter's upper bound.** `vol(P) vol(P°) ≤ 2 ^ d F(P) / (d!) ^ 2` for a full-dimensional
convex polytope `P = -P` in `ℝ^d`, `d ≥ 1`. -/
theorem volumeProductUpperBound : Convex.VolumeProductUpperBound :=
  sorry

/-- **The target.** All eight results above together. -/
theorem flagsAndFaces : FlagsAndFaces.{u} :=
  sorry

end FlagsFaces.Challenge
