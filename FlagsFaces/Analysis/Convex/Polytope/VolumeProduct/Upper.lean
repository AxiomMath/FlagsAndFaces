module

public import Challenge.FlagsAndFaces
import FlagsFaces.Analysis.Convex.Polar
import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.MakaiVolume
import FlagsFaces.Geometry.Convex.Polytope.Face
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The upper bound for the volume product by flags

This file derives the inequality `vol(P) vol(P°) ≤ 2 ^ d F(P) / (d!) ^ 2` for a convex polytope
`P = -P` in Euclidean space of dimension `d`, where `P°` is the polar of `P` and `F(P)` is the
number of its complete flags. It follows from the bound
`Convex.IsPolytope.volume_mul_volume_polarSet_sub_le` for the Makai volume `vol(P) vol((P - P)°)`,
since `P° = 2 (P - P)°` for `P = -P`, and so `vol(P°) = 2 ^ d vol((P - P)°)`.

The source is an unrefereed preprint. Its Corollary 2 is derived here from its Theorem 1, which is
the bound for the Makai volume named above.

## Main statements

* `Convex.IsPolytope.volume_mul_volume_polarSet_le`: the inequality.
* `Convex.volumeProductUpperBound`: the inequality as the target states it, for `P` of full
  dimension `d ≥ 1`.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Corollary 2, p. 1
* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2, p. 2
-/

public section

open MeasureTheory
open scoped Nat Pointwise

namespace Convex

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-- For a set `P = -P` in `ℝ ^ d`, `vol(P°) = 2 ^ d vol((P - P)°)`. -/
private theorem volume_polarSet_eq (hsymm : ∀ x ∈ P, -x ∈ P) :
    volume (polarSet P) = ENNReal.ofReal (2 ^ d) * volume (polarSet (P - P)) := by
  have hpolar : polarSet P = (2 : ℝ) • polarSet (P - P) := by
    ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero' ℝ), mem_polarSet,
      real_inner_smul_right]
    constructor
    · rintro hy _ ⟨a, ha, b, hb, rfl⟩
      have hneg := hy (-b) (hsymm b hb)
      rw [inner_neg_left] at hneg
      rw [inner_sub_left]
      linarith [hy a ha]
    · intro hy x hx
      have hsub := hy (x - -x) (Set.sub_mem_sub hx (hsymm x hx))
      rw [inner_sub_left, inner_neg_left] at hsub
      linarith
  rw [hpolar, Measure.addHaar_smul_of_nonneg _ zero_le_two, finrank_euclideanSpace_fin]

/-- **The upper bound for the volume product by flags** (M. Winter, *A relation between Mahler
volume and flag number for convex polytopes*, arXiv:2610.09990v1, Corollary 2, p. 1). For a convex
polytope `P = -P` in `ℝ ^ d`, `vol(P) vol(P°) ≤ 2 ^ d F(P) / (d!) ^ 2`, where `F(P)` is the number
of the complete flags of `P`. The source is an unrefereed preprint; the inequality is derived here
from its Theorem 1, `Convex.IsPolytope.volume_mul_volume_polarSet_sub_le`.

The dimension of `P` may be smaller than `d`. Then `vol(P) = 0`, and the left side is `0` by the
convention `0 * ∞ = 0`. -/
theorem IsPolytope.volume_mul_volume_polarSet_le (hP : IsPolytope P) (hsymm : ∀ x ∈ P, -x ∈ P) :
    volume P * volume (polarSet P) ≤
      ENNReal.ofReal (2 ^ d * (numFlags P : ℝ) / (d ! : ℝ) ^ 2) := by
  rw [volume_polarSet_eq hsymm, mul_left_comm, mul_div_assoc,
    ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact hP.volume_mul_volume_polarSet_sub_le

/-- **The upper bound for the volume product by flags**, as the target states it: the case of
`Convex.IsPolytope.volume_mul_volume_polarSet_le` in which `P` has full dimension `d ≥ 1`. The
proof discards these two hypotheses, which are not needed. -/
theorem volumeProductUpperBound : VolumeProductUpperBound :=
  fun _ _ _ hP _ hsymm ↦ hP.volume_mul_volume_polarSet_le hsymm

end Convex
