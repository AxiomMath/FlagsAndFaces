module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination

/-!
# The solid simplex

The solid simplex `{x | 0 ≤ x_i for all i, ∑ x_i ≤ 1}` in Euclidean space is convex, and the convex
hull of `d + 1` points of a real vector space is an affine image of the solid simplex of dimension
`d`. (The facet `∑ x_i = 1` of the solid simplex is the standard simplex, which in Mathlib is the
type `Convexity.StdSimplex`.)

## Main definitions

* `solidSimplex`: the solid simplex.

## Main statements

* `convex_solidSimplex`: the solid simplex is convex.
* `convexHull_range_eq_image_solidSimplex`: the convex hull of `p_0, ..., p_d` is the image of the
  solid simplex under `x ↦ p_0 + ∑ x_k (p_k - p_0)`.
-/

public section

/-- The simplex `Δ = {x | 0 ≤ x_i for all i, ∑ x_i ≤ 1}` of full dimension in Euclidean space: the
convex hull of the origin and the standard basis. For the index type `Fin d` it is the simplex
`Δ_d` of dimension `d`. (Its facet `∑ x_i = 1` is the standard simplex, which in Mathlib is the type
`Convexity.StdSimplex`.) -/
def solidSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- A point lies in the solid simplex when its coordinates are nonnegative with sum at most `1`. -/
@[simp]
theorem mem_solidSimplex {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} :
    x ∈ solidSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 :=
  Iff.rfl

/-- The solid simplex is convex. -/
theorem convex_solidSimplex (ι : Type*) [Fintype ι] : Convex ℝ (solidSimplex ι) := by
  intro x hx y hy a b ha hb hab
  rw [mem_solidSimplex] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · calc ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by gcongr <;> simp [hx.2, hy.2]
      _ = 1 := by simpa using hab

/-- The convex hull of the points `p_0, ..., p_d` is the image of the solid simplex under the affine
map `x ↦ p_0 + ∑ x_k (p_k - p_0)`. -/
theorem convexHull_range_eq_image_solidSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (p : Fin (d + 1) → E) :
    convexHull ℝ (Set.range p) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ p 0 + ∑ k, x k • (p k.succ - p 0)) ''
        solidSimplex (Fin d) := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k =>
      refine ⟨EuclideanSpace.single k 1, mem_solidSimplex.2 ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · by_cases h : i = k <;> simp [h]
      · simp
      · simp
  · let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E := AffineMap.const ℝ _ (p 0) +
      (∑ k, (EuclideanSpace.proj k).toLinearMap.smulRight (p k.succ - p 0)).toAffineMap
    have hf : (fun x : EuclideanSpace ℝ (Fin d) ↦ p 0 + ∑ k, x k • (p k.succ - p 0)) = f := by
      ext x
      simp [f]
    exact hf ▸ (convex_solidSimplex (Fin d)).affine_image f
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_solidSimplex] at hx
    have hmem := (convex_convexHull ℝ (Set.range p)).sum_mem (t := Finset.univ)
      (w := Fin.cons (1 - ∑ k, x k) x) (z := p)
      (fun i _ ↦ Fin.cases (sub_nonneg.2 hx.2) hx.1 i) (by simp [Fin.sum_univ_succ])
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    refine Set.mem_of_eq_of_mem ?_ hmem
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul]
    module
