module

public import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Labeling
import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.FlagSimplex
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Geometry.Convex.Polytope.FaceLattice
import FlagsFaces.Geometry.Convex.Polytope.Flags
import FlagsFaces.Geometry.Convex.Polytope.Pulling
import FlagsFaces.MeasureTheory.Measure.Lebesgue.VolumeOfSimplex
import FlagsFaces.Order.FaceLattice.Flags
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Makai volume of a polytope and its number of flags

The Makai volume of a convex polytope `P` in `ℝ^d` is `vol(P) vol((P - P)°)`, where `°` is the
polar. It is at most `F(P) / (d!) ^ 2`, where `F(P)` is the number of the complete flags of `P`. The
bound is a sum over the flags: with a labeling `v` of the vertices of `P` go the simplex
`Δ_v(F) = conv {v(F_0), ..., v(F_d)}` of each flag `F` and the piece `Q_v` of `(P - P)°`, and for
one flag the products `vol(Δ_v(F)) vol(Q_v)` add up to at most `1 / (d!) ^ 2`.

## Main statements

* `sum_volume_convexHull_mul_volume_labelingPolar_le`: the bound for one flag.
* `Convex.IsPolytope.volume_mul_volume_polarSet_sub_le`: the bound for the Makai volume.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Theorem 1 and Lemma 4
-/

public section

open Convex MeasureTheory
open scoped Nat Pointwise

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} {C : ℕ → Face P}

/-- One term of the sum of Lemma 4: `vol(Δ_v(F)) vol(Q_v) = vol(D_v Q_v) / d!`. -/
private theorem volume_convexHull_mul_volume_labelingPolar {n : ℕ}
    (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty) (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) :
    volume (convexHull ℝ (Set.range fun k : Fin (d + 1) ↦ flagVertex v hP hC k)) *
      volume (labelingPolar v) =
    ENNReal.ofReal (1 / (d ! : ℝ)) * volume (flagMap v hP hC '' labelingPolar v) := by
  rw [EuclideanSpace.volume_convexHull_range, Measure.addHaar_image_linearMap, det_flagMap,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  simp

/-- M. Winter, *A relation between Mahler volume and flag number for convex
polytopes*, arXiv:2610.09990v1, Lemma 4, p. 3. For a complete flag `F` of `P`, given by `C` with
`F_k = C (k + 1)`, the products `vol(Δ_v(F)) vol(Q_v)`, summed over all labelings `v` of the
vertices of `P`, add up to at most `1 / (d!) ^ 2`. Here `Δ_v(F) = conv {v(F_0), ..., v(F_d)}`, where
`v(F_k)`, the vertex of least index in `F_k`, is `flagVertex v hP hC k`, and `Q_v` is
`labelingPolar v`. There are always finitely many labelings, and the sum is taken in `ℝ≥0∞`. The
source takes a convex polytope `P` of full dimension `d`; that `P` is nonempty is enough. For a
smaller dimension `vol(Δ_v(F)) = 0`, and every term is `0`, also where `vol(Q_v) = ∞`. -/
theorem sum_volume_convexHull_mul_volume_labelingPolar_le {n : ℕ}
    [Fintype (Fin n ≃ P.extremePoints ℝ)] (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) :
    ∑ v : Fin n ≃ P.extremePoints ℝ,
        volume (convexHull ℝ (Set.range fun k : Fin (d + 1) ↦ flagVertex v hP hC k)) *
        volume (labelingPolar v) ≤
      ENNReal.ofReal (1 / (d ! : ℝ) ^ 2) := by
  simp_rw [volume_convexHull_mul_volume_labelingPolar]
  rw [← Finset.mul_sum, ← one_div_pow, sq, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact (sum_volume_image_flagMap_le hP hC).trans_eq
    (by rw [volume_solidSimplex, Fintype.card_fin])

/-- M. Winter, *A relation between Mahler volume and flag number for convex
polytopes*, arXiv:2610.09990v1, Theorem 1, p. 1. For a convex polytope `P` in `ℝ^d`,
`vol(P) vol((P - P)°) ≤ F(P) / (d!) ^ 2`, where `F(P)` is the number of the complete flags of `P`.
The source takes `P` of full dimension `d`, which is not needed. For a smaller dimension
`vol(P) = 0`, and the left side is `0` by the convention `0 * ∞ = 0`. -/
theorem Convex.IsPolytope.volume_mul_volume_polarSet_sub_le (hP : IsPolytope P) :
    volume P * volume (polarSet (P - P)) ≤
      ENNReal.ofReal ((numFlags P : ℝ) / (d ! : ℝ) ^ 2) := by
  have hfin := hP.finite_face
  have hflags := (Order.finite_rankFlags (faceRank (P := P)) ⊥ ⊤).fintype
  have hvert := hP.finite_extremePoints.to_subtype
  have hlabel := Fintype.ofFinite (Fin (Nat.card (P.extremePoints ℝ)) ≃ P.extremePoints ℝ)
  have hdim : polytopeDim P ≤ d := by
    simpa [polytopeDim] using (vectorSpan ℝ P).finrank_le
  have hcover (v : Fin (Nat.card (P.extremePoints ℝ)) ≃ P.extremePoints ℝ) :
      volume P ≤ ∑ C : Order.rankFlags (faceRank (P := P)) ⊥ ⊤,
        volume (convexHull ℝ
          (Set.range fun k : Fin (d + 1) ↦ flagVertex v hP.nonempty C.2 k)) := by
    refine (measure_mono fun x hx ↦ ?_).trans (measure_iUnion_fintype_le _ _)
    obtain ⟨C, hC, hxC⟩ :=
      Set.mem_iUnion₂.1 ((hP.eq_iUnion_convexHull_flagVertex hdim v).subset hx)
    exact Set.mem_iUnion.2 ⟨⟨C, hC⟩, hxC⟩
  calc
    _ ≤ volume P * ∑ v : Fin (Nat.card (P.extremePoints ℝ)) ≃ P.extremePoints ℝ,
          volume (labelingPolar v) := by
      gcongr
      rw [← iUnion_labelingPolar (Finite.equivFin _).symm]
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ v : Fin (Nat.card (P.extremePoints ℝ)) ≃ P.extremePoints ℝ,
          ∑ C : Order.rankFlags (faceRank (P := P)) ⊥ ⊤,
            volume (convexHull ℝ
              (Set.range fun k : Fin (d + 1) ↦ flagVertex v hP.nonempty C.2 k)) *
            volume (labelingPolar v) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_mul]
      gcongr with v
      exact hcover v
    _ ≤ ∑ _ : Order.rankFlags (faceRank (P := P)) ⊥ ⊤, ENNReal.ofReal (1 / (d ! : ℝ) ^ 2) := by
      rw [Finset.sum_comm]
      gcongr with C
      exact sum_volume_convexHull_mul_volume_labelingPolar_le hP.nonempty C.2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← numFlags_eq_ncard_rankFlags hP.nonempty, nsmul_eq_mul,
        div_eq_mul_one_div (numFlags P : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
