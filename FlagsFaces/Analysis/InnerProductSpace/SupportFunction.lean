module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The support function of a set in a real inner product space

The support function of a set `s` in a real inner product space is the function
`x ↦ ⨆ y : s, ⟪x, y⟫`. It is a supremum in `ℝ`, so it is `0` by convention at every `x` for which
the inner products are not bounded above, and it is `0` everywhere for `s = ∅`.

## Main definitions

* `supportFunction s`: the support function of the set `s`.

## Main statements

* `isBounded_iff_forall_bddAbove_range_inner`: in a complete space, a set is bounded if and only if
  its inner products with each vector are bounded above.
* `exists_submodule_forall_mem_iff_bddAbove_range_inner`: for `s = -s`, the vectors whose inner
  products with the points of `s` are bounded above form a subspace.
* `Bornology.IsBounded.inner_le_supportFunction`, `supportFunction_le`: the support function of a
  nonempty bounded set is the least upper bound of the inner products.
* `Bornology.IsBounded.continuous_supportFunction`: the support function of a bounded set is
  continuous.
* `supportFunction_smul_of_nonneg`: the support function is positively homogeneous.
* `exists_mul_norm_le_inner_of_closedBall_subset`: if the convex hull of `s` contains the ball of
  radius `r` about `0`, then some point of `s` has an inner product with `x` of at least `r * ‖x‖`.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E}

/-- The support function `x ↦ ⨆ y : s, ⟪x, y⟫` of a set `s` in a real inner product space. The
supremum is taken in `ℝ`: where the inner products of `x` with the points of `s` are not bounded
above, the value at `x` is `0` by convention, and not `∞`. For `s = ∅` it is `0` as well. -/
noncomputable def supportFunction (s : Set E) (x : E) : ℝ :=
  ⨆ y : s, ⟪x, (y : E)⟫

/-- The defining formula of `supportFunction`. -/
theorem supportFunction_apply (s : Set E) (x : E) :
    supportFunction s x = ⨆ y : s, ⟪x, (y : E)⟫ := by
  rw [supportFunction]

/-- The support function of the empty set is `0`, since the supremum of no real numbers is `0`. -/
@[simp]
theorem supportFunction_empty : supportFunction (∅ : Set E) = 0 := by
  ext x
  simp [supportFunction_apply]

/-- The support function of a set is `0` at the origin. -/
@[simp]
theorem supportFunction_zero (s : Set E) : supportFunction s 0 = 0 := by
  simp [supportFunction_apply]

/-- The support function is `0` by convention at a vector whose inner products with the points of
the set are not bounded above. -/
theorem supportFunction_of_not_bddAbove {x : E}
    (h : ¬BddAbove (Set.range fun y : s ↦ ⟪x, (y : E)⟫)) : supportFunction s x = 0 :=
  (supportFunction_apply s x).trans (Real.iSup_of_not_bddAbove h)

/-- An upper bound of the inner products of `x` with the points of a nonempty set is an upper bound
of the support function at `x`. -/
theorem supportFunction_le (hs : s.Nonempty) {x : E} {c : ℝ} (h : ∀ y ∈ s, ⟪x, y⟫ ≤ c) :
    supportFunction s x ≤ c :=
  have := hs.to_subtype
  (supportFunction_apply s x).trans_le (ciSup_le fun y ↦ h y y.2)

/-- The inner products of a vector with the points of a bounded set are bounded above. -/
theorem Bornology.IsBounded.bddAbove_range_inner (hs : Bornology.IsBounded s) (x : E) :
    BddAbove (Set.range fun y : s ↦ ⟪x, (y : E)⟫) := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  refine ⟨‖x‖ * R, Set.forall_mem_range.2 fun y ↦ ?_⟩
  exact (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left (hR y y.2) (norm_nonneg x))

/-- In a complete space, a set is bounded if and only if its inner products with each vector are
bounded above. This is the uniform boundedness principle. -/
theorem isBounded_iff_forall_bddAbove_range_inner [CompleteSpace E] :
    Bornology.IsBounded s ↔ ∀ x : E, BddAbove (Set.range fun y : s ↦ ⟪x, (y : E)⟫) := by
  refine ⟨fun hs ↦ hs.bddAbove_range_inner, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun y : s ↦ innerSL ℝ (y : E)) fun x ↦ by
    obtain ⟨M, hM⟩ := h x
    obtain ⟨N, hN⟩ := h (-x)
    refine ⟨max M N, fun y ↦ ?_⟩
    rw [innerSL_apply_apply, real_inner_comm, Real.norm_eq_abs, abs_le']
    exact ⟨(hM ⟨y, rfl⟩).trans (le_max_left M N),
      (inner_neg_left x (y : E)).symm.trans_le ((hN ⟨y, rfl⟩).trans (le_max_right M N))⟩
  exact isBounded_iff_forall_norm_le.2 ⟨C, fun y hy ↦ by simpa using hC ⟨y, hy⟩⟩

/-- For a set `s = -s`, the vectors whose inner products with the points of `s` are bounded above
form a subspace. -/
theorem exists_submodule_forall_mem_iff_bddAbove_range_inner (hs : ∀ y ∈ s, -y ∈ s) :
    ∃ L : Submodule ℝ E, ∀ x, x ∈ L ↔ BddAbove (Set.range fun y : s ↦ ⟪x, (y : E)⟫) := by
  have hiff (x : E) : BddAbove (Set.range fun y : s ↦ ⟪x, (y : E)⟫) ↔
      ∃ M, ∀ y ∈ s, |⟪x, y⟫| ≤ M := by
    refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun y hy ↦ abs_le'.2 ⟨hM ⟨⟨y, hy⟩, rfl⟩, ?_⟩⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, Set.forall_mem_range.2 fun y ↦ (le_abs_self _).trans (hM y y.2)⟩⟩
    simpa using hM ⟨⟨-y, hs y hy⟩, rfl⟩
  refine ⟨{ carrier := {x | ∃ M, ∀ y ∈ s, |⟪x, y⟫| ≤ M}
            zero_mem' := ⟨0, by simp⟩
            add_mem' := ?add
            smul_mem' := ?smul }, fun x ↦ ?mem⟩
  case add =>
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, fun z hz ↦ ?_⟩
    rw [inner_add_left]
    exact (abs_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))
  case smul =>
    rintro c x ⟨M, hM⟩
    refine ⟨|c| * M, fun z hz ↦ ?_⟩
    rw [real_inner_smul_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg c)
  case mem => simp [hiff]

/-- The inner product of `x` with a point of a bounded set is at most the value of the support
function of the set at `x`. -/
theorem Bornology.IsBounded.inner_le_supportFunction (hs : Bornology.IsBounded s) (x : E) {y : E}
    (hy : y ∈ s) : ⟪x, y⟫ ≤ supportFunction s x :=
  (le_ciSup (hs.bddAbove_range_inner x) ⟨y, hy⟩).trans_eq (supportFunction_apply s x).symm

/-- The support function of a nonempty bounded set is at most `c` at `x` if and only if every inner
product of `x` with a point of the set is at most `c`. -/
theorem Bornology.IsBounded.supportFunction_le_iff (hs : Bornology.IsBounded s)
    (hsne : s.Nonempty) {x : E} {c : ℝ} : supportFunction s x ≤ c ↔ ∀ y ∈ s, ⟪x, y⟫ ≤ c :=
  ⟨fun h _ hy ↦ (hs.inner_le_supportFunction x hy).trans h, supportFunction_le hsne⟩

/-- The support function of a bounded set is continuous. -/
theorem Bornology.IsBounded.continuous_supportFunction (hs : Bornology.IsBounded s) :
    Continuous (supportFunction s) := by
  obtain rfl | hsne := s.eq_empty_or_nonempty
  · simp [continuous_zero]
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' R fun x x' ↦
    supportFunction_le hsne fun y hy ↦ ?_).continuous
  have hdist : ⟪x - x', y⟫ ≤ R * dist x x' := by
    rw [dist_eq_norm, mul_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg _))
  rw [inner_sub_left] at hdist
  linarith [hs.inner_le_supportFunction x' hy]

/-- The support function of a set is positively homogeneous. The set need not be bounded. -/
theorem supportFunction_smul_of_nonneg (s : Set E) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    supportFunction s (r • x) = r * supportFunction s x := by
  simp_rw [supportFunction_apply, Real.mul_iSup_of_nonneg hr, real_inner_smul_left]

/-- If the convex hull of `s` contains the closed ball of radius `r` about `0`, then for every `x`
some point of `s` has an inner product with `x` of at least `r * ‖x‖`. -/
theorem exists_mul_norm_le_inner_of_closedBall_subset {r : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall 0 r ⊆ convexHull ℝ s) (x : E) : ∃ y ∈ s, r * ‖x‖ ≤ ⟪y, x⟫ := by
  have hmem : (r * ‖x‖⁻¹) • x ∈ convexHull ℝ s := by
    refine h (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hr inv_mul_le_one
  obtain ⟨y, hy, hle⟩ :=
    ((innerₛₗ ℝ x).convexOn convex_univ).exists_ge_of_mem_convexHull s.subset_univ hmem
  rw [innerₛₗ_apply_apply, innerₛₗ_apply_apply, real_inner_comm y x] at hle
  refine ⟨y, hy, le_of_eq_of_le ?_ hle⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  obtain hx | hx := eq_or_ne ‖x‖ 0
  · simp [hx]
  · field_simp
