module

public import FlagsFaces.Analysis.Convex.SolidSimplex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The volume of a simplex

The solid simplex `{x | 0 ≤ x_i for all i, ∑ x_i ≤ 1}` in the Euclidean space of dimension `n` has
the volume `1 / n!`, and the convex hull of `d + 1` points `p_0, ..., p_d` of `ℝ^d` has the volume
`|det D| / d!`, where `D` is the matrix with the rows `p_{k-1} - p_k` for `k = 1, ..., d`.

## Main statements

* `MeasureTheory.volume_setOfPred_nonneg_and_sum_le`: the volume of `{x | 0 ≤ x_i, ∑ x_i ≤ r}` in
  `ι → ℝ`.
* `volume_solidSimplex`: the volume of the solid simplex.
* `EuclideanSpace.volume_convexHull_range`: the volume of the convex hull of `d + 1` points.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Section 3
-/

public section

open MeasureTheory
open scoped Nat

namespace MeasureTheory

/-- The case `ι = Fin d` of `MeasureTheory.volume_setOfPred_nonneg_and_sum_le`. The proof is by
induction on `d`, by slices along the first coordinate. -/
private theorem volume_setOfPred_nonneg_and_sum_le_fin (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r} = ENNReal.ofReal (r ^ d / d !) := by
  induction d generalizing r with
  | zero =>
    rw [Measure.volume_pi_eq_dirac 0]
    simp [hr]
  | succ d ih =>
    let T : Set (ℝ × (Fin d → ℝ)) := {q | (0 ≤ q.1 ∧ ∀ i, 0 ≤ q.2 i) ∧ q.1 + ∑ i, q.2 i ≤ r}
    have hT : MeasurableSet T := by measurability
    have hslice (t : ℝ) : volume (Prod.mk t ⁻¹' T) =
        (Set.Icc 0 r).indicator (fun t ↦ ENNReal.ofReal ((r - t) ^ d / d !)) t := by
      by_cases ht : t ∈ Set.Icc 0 r
      · rw [Set.indicator_of_mem ht, ← ih (sub_nonneg.2 ht.2)]
        congr 1 with y
        simp [T, ht.1, le_sub_iff_add_le']
      · have hempty : Prod.mk t ⁻¹' T = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
          ht ⟨hy.1.1, (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hy.1.2 i)).trans hy.2⟩
        rw [Set.indicator_of_notMem ht, hempty, measure_empty]
    calc volume {x : Fin (d + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}
        = volume (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0 ⁻¹' T) := by
          congr 1 with x
          simp [T, MeasurableEquiv.piFinSuccAbove, Fin.forall_fin_succ, Fin.sum_univ_succ,
            Fin.tail]
      _ = ∫⁻ t in Set.Icc 0 r, ENNReal.ofReal ((r - t) ^ d / d !) := by
          rw [(volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).measure_preimage_equiv,
            Measure.volume_eq_prod, Measure.prod_apply hT, lintegral_congr hslice,
            lintegral_indicator measurableSet_Icc]
      _ = ENNReal.ofReal (∫ t in 0..r, (r - t) ^ d / d !) := by
          rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc,
            ofReal_integral_eq_lintegral_ofReal]
          · exact Continuous.integrableOn_Icc (by fun_prop)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            have hsub : 0 ≤ r - t := sub_nonneg.2 ht.2
            positivity
      _ = ENNReal.ofReal (r ^ (d + 1) / (d + 1)!) := by
          rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ d / (d ! : ℝ)),
            intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
          congr 1
          push_cast
          field_simp
          simp

/-- For `0 ≤ r` the simplex `{x | 0 ≤ x_i for all i, ∑ x_i ≤ r}` in `ι → ℝ` has the volume
`r ^ n / n!`, where `n` is the number of elements of `ι`. -/
theorem volume_setOfPred_nonneg_and_sum_le (ι : Type*) [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r} =
      ENNReal.ofReal (r ^ Fintype.card ι / (Fintype.card ι)!) := by
  let e := (Fintype.equivFin ι).symm
  rw [← volume_setOfPred_nonneg_and_sum_le_fin _ hr,
    ← (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e).measure_preimage_equiv]
  congr 1 with x
  simp [← e.forall_congr_right, ← e.sum_comp, MeasurableEquiv.coe_piCongrLeft]

end MeasureTheory

/-- The solid simplex `{x | 0 ≤ x_i for all i, ∑ x_i ≤ 1}` in `EuclideanSpace ℝ ι` has the volume
`1 / n!`, where `n` is the number of elements of `ι`. If `ι` is empty, it is the one point of the
space, and its volume is `1`.

The case `ι = Fin d`, where the volume is `1 / d!`, is the last equality of formula (4) in the proof
of Lemma 4, p. 3, of M. Winter, *A relation between Mahler volume and flag number for convex
polytopes*, arXiv:2610.09990v1. -/
theorem volume_solidSimplex (ι : Type*) [Fintype ι] :
    volume (solidSimplex ι) = ENNReal.ofReal (1 / ((Fintype.card ι)! : ℝ)) := by
  have hvol := volume_setOfPred_nonneg_and_sum_le ι zero_le_one
  rw [one_pow] at hvol
  rw [← hvol, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    ι).symm.measure_preimage_equiv]
  congr 1 with x
  simp

/-- The determinant with the rows `p_k - p_0` and the one with the rows `p_{k-1} - p_k` have the
same absolute value. -/
private theorem abs_det_sub_zero_eq_abs_det_castSucc_sub {d : ℕ} (p : Fin (d + 1) → Fin d → ℝ) :
    |(Matrix.of fun k j : Fin d ↦ p k.succ j - p 0 j).det| =
      |(Matrix.of fun k j : Fin d ↦ p k.castSucc j - p k.succ j).det| := by
  have hneg : (Matrix.of fun k j : Fin d ↦ p k.castSucc j - p k.succ j) =
      -Matrix.of fun k j : Fin d ↦ p k.succ j - p k.castSucc j := by
    ext; simp
  rw [hneg, Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  congr 1
  cases d with
  | zero => simp
  | succ d => apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ ↦ 1) <;> simp

/-- (M. Winter, *A relation between Mahler volume and flag number for convex
polytopes*, arXiv:2610.09990v1, the first formula in the proof of Lemma 4, p. 3). The convex hull of
`d + 1` points `p_0, ..., p_d` of `ℝ^d` has the volume `|det D| / d!`, where `D` is the matrix with
the rows `p_0 - p_1, ..., p_{d-1} - p_d`. The source states it for the points `v(F_0), ..., v(F_d)`
of a flag. The points may be affinely dependent; then both sides are `0`.

If the points are affinely independent, they are the vertices of an `Affine.Simplex`, whose
`closedInterior` is this convex hull (`Affine.Simplex.convexHull_eq_closedInterior`). By
`Affine.Simplex.volume_eq_volume_real_closedInterior` the formula then gives the value of Mathlib's
`Affine.Simplex.volume`, which is defined by recursion on the dimension from heights and bases. -/
theorem EuclideanSpace.volume_convexHull_range {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    volume (convexHull ℝ (Set.range p)) =
      ENNReal.ofReal
        (|(Matrix.of fun k j : Fin d ↦ (p k.castSucc - p k.succ) j).det| / (d ! : ℝ)) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A : Matrix (Fin d) (Fin d) ℝ := .of fun k j ↦ p k.succ j - p 0 j
  have himage : convexHull ℝ (Set.range p) =
      (p 0 + ·) '' (Matrix.toLin b b A.transpose '' solidSimplex (Fin d)) := by
    rw [convexHull_range_eq_image_solidSimplex, Set.image_image]
    refine Set.image_congr fun x _ ↦ ?_
    ext j
    simp [b, A, Matrix.toLin_apply, Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply]
  rw [himage, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin, Matrix.det_transpose, volume_solidSimplex, Fintype.card_fin,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div,
    abs_det_sub_zero_eq_abs_det_castSucc_sub fun k ↦ p k]
  simp
