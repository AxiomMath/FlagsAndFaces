module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The log-sum-exp function of a finite set of vectors

For a finite set `S` in a real inner product space and a real number `τ`, this file studies the
function `x ↦ τ⁻¹ log (∑ s ∈ S, exp (τ ⟪s, x⟫))`. For `S` nonempty and `τ > 0` it is a smooth
approximation of `x ↦ max_{s ∈ S} ⟪s, x⟫`, the support function of the convex hull of `S`: the sum
lies between its largest term and `|S|` times this term, so that the function lies between the
maximum and the maximum plus `log |S| / τ`.

For `τ ≠ 0` the gradient at `x` is the mean `∑ s ∈ S, w s • s` of the points of `S`, with the
softmax weights `w s = exp (τ ⟪s, x⟫) / ∑ t ∈ S, exp (τ ⟪t, x⟫)`.

## Main definitions

* `innerLogSumExp S τ`: the function `x ↦ τ⁻¹ log (∑ s ∈ S, exp (τ ⟪s, x⟫))`.
* `innerSoftmax S τ x s`: the softmax weight of `s` at `x`.

## Main statements

* `inner_le_innerLogSumExp`, `innerLogSumExp_le`: the bounds by the maximum and by the maximum plus
  `log |S| / τ`.
* `contDiff_innerLogSumExp`, `hasFDerivAt_innerLogSumExp`,
  `exists_norm_iteratedFDeriv_two_innerLogSumExp_le`: the function is smooth, its derivative is the
  mean with the softmax weights, and its second derivative is bounded.
* `convexOn_innerLogSumExp`: the function is convex for `τ ≥ 0`.
* `strictConvexOn_innerLogSumExp`: the function is strictly convex if no nonzero vector has the same
  inner product with all points of `S`.
-/

public section

open scoped Gradient RealInnerProductSpace

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset E} {τ : ℝ}

/-- The log-sum-exp function `τ⁻¹ log (∑ s ∈ S, exp (τ ⟪s, x⟫))` of a finite set `S`. For `S`
nonempty and `τ > 0` it is a smooth approximation of `max_{s ∈ S} ⟪s, x⟫`. For `S = ∅` and for
`τ = 0` it is `0` by convention. -/
noncomputable def innerLogSumExp (S : Finset E) (τ : ℝ) (x : E) : ℝ :=
  τ⁻¹ * Real.log (∑ s ∈ S, Real.exp (τ * ⟪s, x⟫))

/-- The softmax weight `exp (τ ⟪s, x⟫) / ∑ t ∈ S, exp (τ ⟪t, x⟫)` of the point `s` at `x`. -/
noncomputable def innerSoftmax (S : Finset E) (τ : ℝ) (x s : E) : ℝ :=
  Real.exp (τ * ⟪s, x⟫) / ∑ t ∈ S, Real.exp (τ * ⟪t, x⟫)

/-- The defining formula of `innerLogSumExp`. -/
lemma innerLogSumExp_apply (S : Finset E) (τ : ℝ) (x : E) :
    innerLogSumExp S τ x = τ⁻¹ * Real.log (∑ s ∈ S, Real.exp (τ * ⟪s, x⟫)) := by
  rw [innerLogSumExp]

/-- The defining formula of `innerSoftmax`. -/
lemma innerSoftmax_apply (S : Finset E) (τ : ℝ) (x s : E) :
    innerSoftmax S τ x s = Real.exp (τ * ⟪s, x⟫) / ∑ t ∈ S, Real.exp (τ * ⟪t, x⟫) := by
  rw [innerSoftmax]

/-- The log-sum-exp function of the empty set is `0`, since `Real.log 0 = 0`. -/
@[simp]
lemma innerLogSumExp_empty (τ : ℝ) : innerLogSumExp (∅ : Finset E) τ = 0 := by
  ext x
  simp [innerLogSumExp_apply]

/-- The log-sum-exp function with parameter `0` is `0`, since `0⁻¹ = 0`. -/
@[simp]
lemma innerLogSumExp_zero (S : Finset E) : innerLogSumExp S 0 = 0 := by
  ext x
  simp [innerLogSumExp_apply]

/-- The exponential of `τ` times the log-sum-exp function is the sum of the exponentials. -/
lemma exp_mul_innerLogSumExp (hS : S.Nonempty) (hτ : τ ≠ 0) (x : E) :
    Real.exp (τ * innerLogSumExp S τ x) = ∑ s ∈ S, Real.exp (τ * ⟪s, x⟫) := by
  rw [innerLogSumExp_apply, mul_inv_cancel_left₀ hτ,
    Real.exp_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS)]

/-- The softmax weights are nonnegative. -/
lemma innerSoftmax_nonneg (S : Finset E) (τ : ℝ) (x s : E) : 0 ≤ innerSoftmax S τ x s := by
  rw [innerSoftmax_apply]
  positivity

/-- The softmax weights of a nonempty set are positive. -/
lemma innerSoftmax_pos (hS : S.Nonempty) (τ : ℝ) (x s : E) : 0 < innerSoftmax S τ x s := by
  rw [innerSoftmax_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS)

/-- The softmax weights of a nonempty set have sum `1`. -/
lemma sum_innerSoftmax (hS : S.Nonempty) (τ : ℝ) (x : E) : ∑ s ∈ S, innerSoftmax S τ x s = 1 := by
  simp_rw [innerSoftmax_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS).ne'

/-- The softmax weight written with the log-sum-exp function. -/
lemma innerSoftmax_eq_exp (hS : S.Nonempty) (hτ : τ ≠ 0) (x s : E) :
    innerSoftmax S τ x s = Real.exp (τ * (⟪s, x⟫ - innerLogSumExp S τ x)) := by
  rw [innerSoftmax_apply, mul_sub, Real.exp_sub, exp_mul_innerLogSumExp hS hτ]

/-- The log-sum-exp function is at least `⟪s, x⟫` for each `s ∈ S`. -/
lemma inner_le_innerLogSumExp (hτ : 0 < τ) {s : E} (hs : s ∈ S) (x : E) :
    ⟪s, x⟫ ≤ innerLogSumExp S τ x := by
  refine le_of_mul_le_mul_left (Real.exp_le_exp.1 ?_) hτ
  rw [exp_mul_innerLogSumExp ⟨s, hs⟩ hτ.ne']
  exact Finset.single_le_sum (f := fun s ↦ Real.exp (τ * ⟪s, x⟫))
    (fun _ _ ↦ (Real.exp_pos _).le) hs

/-- The log-sum-exp function exceeds each upper bound of the numbers `⟪s, x⟫` with `s ∈ S` by at
most `log |S| / τ`. -/
lemma innerLogSumExp_le (hS : S.Nonempty) (hτ : 0 < τ) {x : E} {c : ℝ}
    (hc : ∀ s ∈ S, ⟪s, x⟫ ≤ c) : innerLogSumExp S τ x ≤ c + Real.log S.card / τ := by
  have hcard : (0 : ℝ) < S.card := mod_cast hS.card_pos
  have hle : Real.exp (τ * innerLogSumExp S τ x) ≤ Real.exp (Real.log S.card + τ * c) := by
    rw [exp_mul_innerLogSumExp hS hτ.ne', Real.exp_add, Real.exp_log hcard, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun s hs ↦
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hc s hs) hτ.le)
  refine le_of_mul_le_mul_left ((Real.exp_le_exp.1 hle).trans_eq ?_) hτ
  field_simp
  ring

/-- The log-sum-exp function of a symmetric set is even. -/
lemma innerLogSumExp_neg (hS : ∀ s ∈ S, -s ∈ S) (x : E) :
    innerLogSumExp S τ (-x) = innerLogSumExp S τ x := by
  rw [innerLogSumExp_apply, innerLogSumExp_apply]
  congr 2
  exact Finset.sum_nbij' (fun s ↦ -s) (fun s ↦ -s) hS hS (by simp) (by simp) (by simp)

/-- The mean of the numbers `exp (τ ⟪s, w⟫)` with the softmax weights at `z` is the exponential of
`τ` times the increment of the log-sum-exp function from `z` to `z + w`. -/
lemma sum_innerSoftmax_mul_exp (hS : S.Nonempty) (τ : ℝ) (z w : E) :
    ∑ s ∈ S, innerSoftmax S τ z s * Real.exp (τ * ⟪s, w⟫) =
      Real.exp (τ * (innerLogSumExp S τ (z + w) - innerLogSumExp S τ z)) := by
  obtain rfl | hτ := eq_or_ne τ 0
  · simp [sum_innerSoftmax hS]
  rw [mul_sub, Real.exp_sub, exp_mul_innerLogSumExp hS hτ, exp_mul_innerLogSumExp hS hτ,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [innerSoftmax_apply, inner_add_right, mul_add, Real.exp_add, div_mul_eq_mul_div]

end SeminormedAddCommGroup

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset E} {τ : ℝ}

/-- The log-sum-exp function is smooth. -/
@[fun_prop]
lemma contDiff_innerLogSumExp {n : WithTop ℕ∞} : ContDiff ℝ n (innerLogSumExp S τ) := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · rw [innerLogSumExp_empty]
    exact contDiff_const
  · rw [funext (innerLogSumExp_apply S τ)]
    exact contDiff_const.mul <| ContDiff.log
      (ContDiff.sum fun _ _ ↦ (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).exp)
      fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS).ne'

/-- The derivative of the log-sum-exp function is the mean of the points of `S` with the softmax
weights, as a linear form. -/
lemma hasFDerivAt_innerLogSumExp (hτ : τ ≠ 0) (x : E) :
    HasFDerivAt (innerLogSumExp S τ) (∑ s ∈ S, innerSoftmax S τ x s • innerSL ℝ s) x := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simpa using hasFDerivAt_zero x
  have hsum : HasFDerivAt (fun y ↦ ∑ s ∈ S, Real.exp (τ * ⟪s, y⟫))
      (∑ s ∈ S, Real.exp (τ * ⟪s, x⟫) • τ • innerSL ℝ s) x :=
    HasFDerivAt.fun_sum fun s _ ↦ ((innerSL ℝ s).hasFDerivAt.const_mul τ).exp
  have hpos := Finset.sum_pos (fun s _ ↦ Real.exp_pos (τ * ⟪s, x⟫)) hS
  rw [funext (innerLogSumExp_apply S τ)]
  refine ((hsum.log hpos.ne').const_mul τ⁻¹).congr_fderiv ?_
  simp_rw [Finset.smul_sum, smul_smul, innerSoftmax_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  field_simp

/-- The derivative of the log-sum-exp function in a direction. -/
lemma fderiv_innerLogSumExp_apply (hτ : τ ≠ 0) (x w : E) :
    fderiv ℝ (innerLogSumExp S τ) x w = ∑ s ∈ S, innerSoftmax S τ x s * ⟪s, w⟫ := by
  simp [(hasFDerivAt_innerLogSumExp hτ x).fderiv]

/-- The second derivative of the log-sum-exp function is bounded. -/
lemma exists_norm_iteratedFDeriv_two_innerLogSumExp_le (S : Finset E) (τ : ℝ) :
    ∃ M, ∀ x, ‖iteratedFDeriv ℝ 2 (innerLogSumExp S τ) x‖ ≤ M := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain rfl | hτ := eq_or_ne τ 0
  · exact ⟨0, by simp⟩
  set R := ∑ s ∈ S, ‖s‖
  have hR {s : E} (hs : s ∈ S) : ‖innerSL ℝ s‖ ≤ R := by
    rw [innerSL_apply_norm]
    exact Finset.single_le_sum (f := fun s : E ↦ ‖s‖) (fun _ _ ↦ norm_nonneg _) hs
  refine ⟨|τ| * (R + R) * R, fun x ↦ ?_⟩
  have hnonneg := innerSoftmax_nonneg S τ x
  set L := ∑ s ∈ S, innerSoftmax S τ x s • innerSL ℝ s
  have hL : ‖L‖ ≤ R := by
    refine (norm_sum_le_of_le S fun s hs ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, sum_innerSoftmax hS τ x, one_mul])
    rw [norm_smul, Real.norm_of_nonneg (hnonneg s)]
    exact mul_le_mul_of_nonneg_left (hR hs) (hnonneg s)
  have hweight (s : E) : HasFDerivAt (fun y ↦ innerSoftmax S τ y s)
      (innerSoftmax S τ x s • τ • (innerSL ℝ s - L)) x := by
    simp_rw [innerSoftmax_eq_exp hS hτ]
    exact (((innerSL ℝ s).hasFDerivAt.sub (hasFDerivAt_innerLogSumExp hτ x)).const_mul τ).exp
  have hderiv : HasFDerivAt (fderiv ℝ (innerLogSumExp S τ))
      (∑ s ∈ S, (innerSoftmax S τ x s • τ • (innerSL ℝ s - L)).smulRight (innerSL ℝ s)) x := by
    rw [funext fun y ↦ (hasFDerivAt_innerLogSumExp (S := S) hτ y).fderiv]
    exact HasFDerivAt.fun_sum fun s _ ↦ (hweight s).smul_const (innerSL ℝ s)
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hderiv.fderiv]
  refine (norm_sum_le_of_le S fun s hs ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, sum_innerSoftmax hS τ x, one_mul])
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (hnonneg s), Real.norm_eq_abs, mul_assoc]
  have hsub : ‖innerSL ℝ s - L‖ ≤ R + R := (norm_sub_le _ _).trans (add_le_add (hR hs) hL)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hL
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsub (abs_nonneg τ))
    (hR hs) (norm_nonneg _) (by positivity)) (hnonneg s)

/-- The mean of the numbers `τ ⟪s, w⟫` with the softmax weights, as it stands in Jensen's
inequality for the two lemmas below. -/
private lemma sum_innerSoftmax_mul_mul_inner (S : Finset E) (τ : ℝ) (z w : E) :
    ∑ s ∈ S, innerSoftmax S τ z s * (τ * ⟪s, w⟫) =
      τ * fderiv ℝ (innerLogSumExp S τ) z w := by
  obtain rfl | hτ := eq_or_ne τ 0
  · simp
  rw [fderiv_innerLogSumExp_apply hτ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ mul_left_comm _ _ _

/-- The log-sum-exp function lies above its tangent hyperplanes if `τ ≥ 0`. -/
lemma innerLogSumExp_add_fderiv_le (hτ : 0 ≤ τ) (z w : E) :
    innerLogSumExp S τ z + fderiv ℝ (innerLogSumExp S τ) z w ≤ innerLogSumExp S τ (z + w) := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  obtain rfl | hτ := hτ.eq_or_lt
  · simp
  have hjensen := convexOn_exp.map_sum_le (t := S) (w := innerSoftmax S τ z)
    (p := fun s ↦ τ * ⟪s, w⟫) (fun s _ ↦ innerSoftmax_nonneg S τ z s)
    (sum_innerSoftmax hS τ z) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, sum_innerSoftmax_mul_exp hS, sum_innerSoftmax_mul_mul_inner,
    Real.exp_le_exp] at hjensen
  linarith [le_of_mul_le_mul_left hjensen hτ]

/-- The log-sum-exp function lies strictly above its tangent hyperplanes, in each direction `w` for
which `⟪s, w⟫` is not constant on `S`. -/
lemma innerLogSumExp_add_fderiv_lt (hτ : 0 < τ) (z : E) {w : E}
    (hw : ∃ s ∈ S, ∃ t ∈ S, ⟪s, w⟫ ≠ ⟪t, w⟫) :
    innerLogSumExp S τ z + fderiv ℝ (innerLogSumExp S τ) z w < innerLogSumExp S τ (z + w) := by
  have hS : S.Nonempty := hw.imp fun _ h ↦ h.1
  have hjensen := strictConvexOn_exp.map_sum_lt (t := S) (w := innerSoftmax S τ z)
    (p := fun s ↦ τ * ⟪s, w⟫) (fun s _ ↦ innerSoftmax_pos hS τ z s)
    (sum_innerSoftmax hS τ z) (fun _ _ ↦ Set.mem_univ _) (by simpa [hτ.ne'] using hw)
  simp only [smul_eq_mul, sum_innerSoftmax_mul_exp hS, sum_innerSoftmax_mul_mul_inner,
    Real.exp_lt_exp] at hjensen
  linarith [lt_of_mul_lt_mul_left hjensen hτ.le]

/-- The log-sum-exp function is convex if `τ ≥ 0`. -/
lemma convexOn_innerLogSumExp (hτ : 0 ≤ τ) : ConvexOn ℝ Set.univ (innerLogSumExp S τ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y with hz
  obtain rfl : a = 1 - b := by linarith
  have hx : x - z = b • (x - y) := by rw [hz]; module
  have hy : y - z = (1 - b) • (y - x) := by rw [hz]; module
  have hxz := innerLogSumExp_add_fderiv_le (S := S) hτ z (x - z)
  have hyz := innerLogSumExp_add_fderiv_le (S := S) hτ z (y - z)
  rw [add_sub_cancel, hx, map_smul, map_sub, smul_eq_mul] at hxz
  rw [add_sub_cancel, hy, map_smul, map_sub, smul_eq_mul] at hyz
  rw [smul_eq_mul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hxz ha, mul_le_mul_of_nonneg_left hyz hb]

/-- The log-sum-exp function is strictly convex if no nonzero vector has the same inner product with
all points of `S`. -/
lemma strictConvexOn_innerLogSumExp (hτ : 0 < τ)
    (hS : ∀ w : E, w ≠ 0 → ∃ s ∈ S, ∃ t ∈ S, ⟪s, w⟫ ≠ ⟪t, w⟫) :
    StrictConvexOn ℝ Set.univ (innerLogSumExp S τ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y with hz
  obtain rfl : a = 1 - b := by linarith
  have hx : x - z = b • (x - y) := by rw [hz]; module
  have hy : y - z = (1 - b) • (y - x) := by rw [hz]; module
  have hxz := innerLogSumExp_add_fderiv_lt hτ z
    (hS _ (hx ▸ smul_ne_zero hb.ne' (sub_ne_zero.2 hxy)))
  have hyz := innerLogSumExp_add_fderiv_lt hτ z
    (hS _ (hy ▸ smul_ne_zero ha.ne' (sub_ne_zero.2 hxy.symm)))
  rw [add_sub_cancel, hx, map_smul, map_sub, smul_eq_mul] at hxz
  rw [add_sub_cancel, hy, map_smul, map_sub, smul_eq_mul] at hyz
  rw [smul_eq_mul, smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left hxz ha, mul_lt_mul_of_pos_left hyz hb]

/-- The radial derivative `⟪x, ∇ f x⟫` of the log-sum-exp function `f` is at least `⟪s, x⟫`, for
each `s ∈ S`, up to the constant `log |S| / τ`. -/
lemma inner_sub_le_inner_gradient_innerLogSumExp [CompleteSpace E] (hτ : 0 < τ) {s : E}
    (hs : s ∈ S) (x : E) :
    ⟪s, x⟫ - Real.log S.card / τ ≤ ⟪x, ∇ (innerLogSumExp S τ) x⟫ := by
  have h0 : innerLogSumExp S τ 0 ≤ 0 + Real.log S.card / τ :=
    innerLogSumExp_le ⟨s, hs⟩ hτ (by simp)
  have htangent := innerLogSumExp_add_fderiv_le (S := S) hτ.le x (-x)
  rw [add_neg_cancel, map_neg] at htangent
  rw [real_inner_comm _ x, inner_gradient_left]
  linarith [inner_le_innerLogSumExp hτ hs x]

end NormedAddCommGroup
