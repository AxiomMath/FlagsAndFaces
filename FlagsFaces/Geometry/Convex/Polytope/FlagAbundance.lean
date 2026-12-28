module

public import Challenge.FlagsAndFaces
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Geometry.Convex.Polytope.FaceLattice
import FlagsFaces.Geometry.Convex.Polytope.Flags
import FlagsFaces.Order.FaceLattice.Branching
import FlagsFaces.Order.FaceLattice.Cutting
import FlagsFaces.Order.FaceLattice.Marking
import FlagsFaces.Order.FaceLattice.Quartic
import FlagsFaces.Order.FaceLattice.WeightedStep

/-!
# Flag abundances and markings in a convex polytope

This file proves the results of Sections 2 and 3 of the source for the faces of a convex polytope:
the bounds that link the numbers of its flags and of its faces with the mean flag abundances
`F_{i,j}` and with the outputs of markings. Each is the case of the face lattice of a polytope of a
theorem on thin lattices.

## Main statements

* `Convex.cuttingBound`: Proposition A.
* `Convex.branchingBound`: Proposition B.
* `Convex.weightedStepBound`: Proposition C.
* `Convex.quarticBound`: inequality (4).
* `Convex.IsPolytope.disjoint_markingOutputs`: different markings have disjoint sets of outputs.
* `Convex.IsPolytope.two_pow_sub_one_le_numFaces`: a `d`-polytope has at least `2 ^ (d + 1) - 1`
  nonempty faces.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

universe u

namespace Convex

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}

/-- Bondarenko and Poliakova, Section 2, p. 3: different markings of one complete flag of a polytope
give disjoint sets of outputs. -/
theorem IsPolytope.disjoint_markingOutputs (hP : IsPolytope P) {C : ℕ → Face P}
    (hC : C ∈ Order.rankFlags faceRank (⊥ : Face P) ⊤) {M M' : Finset ℕ}
    (hM : M ⊆ Finset.Icc 1 (polytopeDim P + 1)) (hM' : M' ⊆ Finset.Icc 1 (polytopeDim P + 1))
    (hne : M ≠ M') :
    Disjoint (Order.markingOutputs faceRank C M) (Order.markingOutputs faceRank C M') := by
  rw [← faceRank_top hP.nonempty] at hM hM'
  exact hP.isThinLattice_faceRank.disjoint_markingOutputs hC hM hM' hne

/-- Bondarenko and Poliakova, Section 2, p. 3: `N(P) ≥ 2 ^ r - 1` for a convex polytope `P` of rank
`r = dim P + 1`. -/
theorem IsPolytope.two_pow_sub_one_le_numFaces (hP : IsPolytope P) :
    2 ^ (polytopeDim P + 1) - 1 ≤ numFaces P := by
  have hfin := hP.finite_face
  rw [← faceRank_top hP.nonempty, numFaces_eq_ncard_ne_bot]
  exact hP.isThinLattice_faceRank.two_pow_sub_one_le_ncard

end

/-- Bondarenko and Poliakova, **Proposition A** (Cutting), p. 3, for convex polytopes. -/
theorem cuttingBound : CuttingBound.{u} := by
  intro V _ _ P k hP hk
  rw [numFlags_eq_ncard_rankFlags hP.nonempty, numFaces_eq_ncard_ne_bot]
  exact hP.isThinLattice_faceRank.ncard_rankFlags_div_factorial_le_sq (by lia)
    ((faceRank_top hP.nonempty).trans hk)

/-- Bondarenko and Poliakova, **Proposition B** (Branching), p. 3, for convex polytopes. -/
theorem branchingBound : BranchingBound.{u} := by
  intro V _ _ P k M hP hk hM hcard
  exact hP.isThinLattice_faceRank.meanAbundance_mul_le_meanOutputs
    ((faceRank_top hP.nonempty).trans hk) hM hcard

/-- Bondarenko and Poliakova, **Proposition C** (Weighted step), p. 4, for the faces of a convex
polytope. -/
theorem weightedStepBound : WeightedStepBound.{u} := by
  -- The proof needs neither `A ≤ Y` nor `2 ≤ m`: the two hypotheses are discarded here.
  intro V _ _ P A Y w m s hP _ hm _ hw hs hsm
  exact hP.isThinLattice_faceRank.geomMean_mul_flagAbundance_div_le hm hw hs hsm

/-- Bondarenko and Poliakova, **inequality (4)**, p. 3, for convex polytopes of rank `4 * k`. -/
theorem quarticBound : QuarticBound.{u} := by
  intro V _ _ P k hP hk
  rw [numFlags_eq_ncard_rankFlags hP.nonempty, numFaces_eq_ncard_ne_bot]
  exact hP.isThinLattice_faceRank.ncard_rankFlags_div_factorial_le_pow_four (by lia)
    ((faceRank_top hP.nonempty).trans hk)

end Convex
