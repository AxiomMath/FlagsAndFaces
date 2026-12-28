module

public import FlagsFaces.Geometry.Convex.Polytope.LeastVertex
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.Determinant
import FlagsFaces.Analysis.Convex.Polar
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The pieces of the polar and the linear maps of a vertex labeling

Let `P` be a convex polytope in `ℝ^d` and let `Q` be the polar of `P - P`. A labeling `v` of the
vertices of `P` by `1, ..., n` cuts out of `Q` the piece `Q_v` of those `t` for which
`⟪t, v_1⟫ ≤ ... ≤ ⟪t, v_n⟫`. A complete flag `F_0 ⊂ F_1 ⊂ ... ⊂ F_d = P` and the labeling `v` give
the linear map `D_v` with the coordinates `⟪t, v(F_{k-1}) - v(F_k)⟫` for `k = 1, ..., d`, where
`v(F)` is the vertex of least index in the face `F`. This file holds the definitions and their basic
properties.

## Main definitions

* `labelingPolar`: the piece `Q_v` of the polar of `P - P`.
* `flagMap`: the linear map `D_v` of a flag and a labeling.

## Main statements

* `convex_labelingPolar`: the set `Q_v` is convex.
* `iUnion_labelingPolar`: the union of the sets `Q_v` is the polar of `P - P`.
* `det_flagMap`: the determinant of `D_v`.

## Implementation notes

* A labeling is an equivalence `v : Fin n ≃ P.extremePoints ℝ`, so `n` is the number of vertices.
  The definitions make sense for any set `P`, whose extreme points are called its vertices here.
* A complete flag is an element `C` of `Order.rankFlags faceRank ⊥ ⊤`, and the vertex `v(F_k)` is
  `flagVertex v hP hC k`, where `hP` says that `P` is nonempty and `hC` that `C` is a complete flag.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990v1, Sections 2 and 3
-/

public section

open Convex
open scoped Pointwise RealInnerProductSpace

variable {d n : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-! ### The pieces of the polar -/

/-- The piece `Q_v` of the polar `Q` of `P - P` that belongs to a labeling `v` of the vertices of
`P`: the points `t` of `Q` with `⟪t, v_1⟫ ≤ ... ≤ ⟪t, v_n⟫`. -/
def labelingPolar (v : Fin n ≃ P.extremePoints ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | t ∈ polarSet (P - P) ∧ Monotone fun i ↦ ⟪t, v i⟫}

/-- A point `t` lies in `Q_v` when it lies in the polar of `P - P` and `⟪t, v i⟫` increases with
`i`. -/
theorem mem_labelingPolar {v : Fin n ≃ P.extremePoints ℝ} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ labelingPolar v ↔ t ∈ polarSet (P - P) ∧ Monotone fun i ↦ ⟪t, v i⟫ :=
  Iff.rfl

/-- The set `Q_v` is convex. -/
theorem convex_labelingPolar (v : Fin n ≃ P.extremePoints ℝ) : Convex ℝ (labelingPolar v) := by
  have h : labelingPolar v = polarSet (P - P) ∩ ⋂ (i) (j) (_ : i ≤ j),
      {t | 0 ≤ innerₛₗ ℝ ((v j : EuclideanSpace ℝ (Fin d)) - v i) t} := by
    ext t
    simp [mem_labelingPolar, Monotone, real_inner_comm t]
  rw [h]
  exact (convex_polarSet _).inter <| convex_iInter fun i ↦ convex_iInter₂ fun j _ ↦
    convex_halfSpace_ge (innerₛₗ ℝ _).isLinear 0

/-- If `P` has finitely many vertices, then the pieces `Q_v` cover the polar of `P - P`: sort the
vertices `x` of `P` by `⟪t, x⟫`. -/
theorem iUnion_labelingPolar (e : Fin n ≃ P.extremePoints ℝ) :
    ⋃ v : Fin n ≃ P.extremePoints ℝ, labelingPolar v = polarSet (P - P) :=
  Set.Subset.antisymm (Set.iUnion_subset fun _ _ ht ↦ (mem_labelingPolar.1 ht).1) fun t ht ↦
    Set.mem_iUnion.2 ⟨(Tuple.sort fun i ↦ ⟪t, e i⟫).trans e,
      mem_labelingPolar.2 ⟨ht, Tuple.monotone_sort fun i ↦ ⟪t, e i⟫⟩⟩

/-! ### The linear map of a flag -/

variable {C : ℕ → Face P}

/-- The linear map `D_v` of a labeling `v` of the vertices of `P` and a complete flag
`F_0 ⊂ F_1 ⊂ ... ⊂ F_d = P`, given by the matrix with the rows
`v(F_0) - v(F_1), ..., v(F_{d-1}) - v(F_d)`, where `v(F_k)` is `flagVertex v hP hC k`. -/
noncomputable def flagMap (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun k ↦
    innerₛₗ ℝ (flagVertex v hP hC k - flagVertex v hP hC (k + 1))

/-- The coordinates of `D_v t` are `⟪t, v(F_k) - v(F_{k+1})⟫` for `k = 0, ..., d - 1`. -/
theorem flagMap_apply (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) (t : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    flagMap v hP hC t k = ⟪t, flagVertex v hP hC k - flagVertex v hP hC (k + 1)⟫ := by
  simp [flagMap, inner_sub_right, real_inner_comm t]

/-- The determinant of `D_v` is that of the matrix with the rows `v(F_k) - v(F_{k+1})`. -/
theorem det_flagMap (v : Fin n ≃ P.extremePoints ℝ) (hP : P.Nonempty)
    (hC : C ∈ Order.rankFlags faceRank ⊥ ⊤) :
    LinearMap.det (flagMap v hP hC) = (Matrix.of fun k j : Fin d ↦
      (flagVertex v hP hC k - flagVertex v hP hC (k + 1)) j).det := by
  rw [← LinearMap.det_toLin (PiLp.basisFun 2 ℝ (Fin d)), ← Matrix.toLpLin_eq_toLin]
  congr 1
  ext t k
  simp [flagMap_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct]
