module

public import Challenge.FlagsAndFaces
import Mathlib.Analysis.MeanInequalities

/-!
# Geometric means over a set

This file proves basic properties of `Set.geomMean s g`, the geometric mean of a real function `g`
over a set `s`. Over an infinite set, and over the empty set, every geometric mean is `1`, by the
convention that `Set.ncard` is then `0`.

## Main statements

* `Set.geomMean_mul`, `Set.geomMean_inv`, `Set.geomMean_div`: geometric means of products,
  inverses and quotients.
* `Set.BijOn.geomMean_comp`: geometric means are invariant under reindexing.
* `Set.geomMean_mono`: geometric means of nonnegative functions are monotone in the function.
* `Set.geomMean_le_geomMean_iff`: over a finite set, geometric means compare as the products do.
* `Set.geomMean_le_arith_mean`: the inequality of the geometric and the arithmetic mean.
* `Set.geomMean_le_geomMean_of_finsum_div_le`: geometric means compare if the quotients of the
  values have arithmetic mean at most `1`.
* `Set.ncard_le_ncard_image_mul_geomMean`: a bound for the number of elements of a set by the
  geometric mean of the sizes of the fibres of a function.
-/

public section

namespace Set

variable {α β : Type*} {s : Set α} {f g : α → ℝ}

/-- The geometric mean over the empty set is `1`. -/
@[simp]
theorem geomMean_empty (f : α → ℝ) : (∅ : Set α).geomMean f = 1 := by
  simp [geomMean]

/-- The geometric mean over an infinite set is `1` by convention. -/
theorem Infinite.geomMean (hs : s.Infinite) (f : α → ℝ) : s.geomMean f = 1 := by
  simp [Set.geomMean, hs.ncard]

/-- The geometric mean over `s` depends only on the values on `s`. -/
theorem geomMean_congr (h : ∀ x ∈ s, f x = g x) : s.geomMean f = s.geomMean g := by
  rw [geomMean, geomMean, finprod_mem_congr rfl h]

/-- Geometric means are invariant under reindexing by a bijection. -/
theorem BijOn.geomMean_comp {t : Set β} {e : α → β} (he : BijOn e s t) (k : β → ℝ) :
    s.geomMean (fun x ↦ k (e x)) = t.geomMean k := by
  rw [geomMean, geomMean, he.ncard_eq, finprod_mem_eq_of_bijOn e he fun _ _ ↦ rfl]

/-- The geometric mean of a function that is nonnegative on `s` is nonnegative. -/
theorem geomMean_nonneg (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ s.geomMean f := by
  rw [geomMean]
  exact Real.rpow_nonneg (finprod_cond_nonneg hf) _

/-- The geometric mean of a function that is positive on `s` is positive. -/
theorem geomMean_pos (hf : ∀ x ∈ s, 0 < f x) : 0 < s.geomMean f := by
  rw [geomMean]
  exact Real.rpow_pos_of_pos
    (finprod_mem_induction (0 < ·) one_pos (fun _ _ ↦ mul_pos) hf) _

/-- The geometric mean of a constant over a finite nonempty set is that constant. -/
theorem geomMean_const (hs : s.Finite) (hne : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    s.geomMean (fun _ ↦ c) = c := by
  rw [geomMean, finprod_mem_eq_finite_toFinset_prod _ hs, Finset.prod_const,
    ← ncard_eq_toFinset_card s hs, Real.pow_rpow_inv_natCast hc (hne.ncard_pos hs).ne']

/-- The geometric mean of a product is the product of the geometric means. It is enough that one
factor is nonnegative on `s`. Over an infinite set all three means are `1` by convention. -/
theorem geomMean_mul (hg : ∀ x ∈ s, 0 ≤ g x) :
    s.geomMean (fun x ↦ f x * g x) = s.geomMean f * s.geomMean g := by
  obtain hs | hs := s.finite_or_infinite
  swap
  · simp [hs.geomMean]
  have hQ : 0 ≤ ∏ᶠ x ∈ s, g x := finprod_cond_nonneg hg
  rw [geomMean, geomMean, geomMean, finprod_mem_mul_distrib hs]
  obtain hP | hP := le_or_gt 0 (∏ᶠ x ∈ s, f x)
  · exact Real.mul_rpow hP hQ
  obtain hQ | hQ := hQ.eq_or_lt
  · obtain hz | hz := eq_or_ne ((s.ncard : ℝ)⁻¹) 0
    · simp [hz]
    · rw [← hQ, mul_zero, Real.zero_rpow hz, mul_zero]
  · rw [Real.rpow_def_of_neg (mul_neg_of_neg_of_pos hP hQ), Real.rpow_def_of_neg hP,
      Real.rpow_def_of_pos hQ, Real.log_mul hP.ne hQ.ne', add_mul, Real.exp_add]
    ring

/-- The geometric mean of the inverses is the inverse of the geometric mean. Over an infinite set
both means are `1` by convention. -/
theorem geomMean_inv (hg : ∀ x ∈ s, 0 ≤ g x) :
    s.geomMean (fun x ↦ (g x)⁻¹) = (s.geomMean g)⁻¹ := by
  obtain hs | hs := s.finite_or_infinite
  · rw [geomMean, geomMean, finprod_mem_inv_distrib _ hs, Real.inv_rpow (finprod_cond_nonneg hg)]
  · simp [hs.geomMean]

/-- The geometric mean of a quotient is the quotient of the geometric means. It is enough that the
divisor is nonnegative on `s`. Over an infinite set all three means are `1` by convention. -/
theorem geomMean_div (hg : ∀ x ∈ s, 0 ≤ g x) :
    s.geomMean (fun x ↦ f x / g x) = s.geomMean f / s.geomMean g := by
  simp only [div_eq_mul_inv]
  rw [geomMean_mul fun x hx ↦ inv_nonneg.2 (hg x hx), geomMean_inv hg]

/-- Geometric means over one finite set compare as the products do. Over the empty set the
products and the geometric means are all `1`. -/
theorem geomMean_le_geomMean_iff (hs : s.Finite) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hg : ∀ x ∈ s, 0 ≤ g x) :
    s.geomMean f ≤ s.geomMean g ↔ ∏ᶠ x ∈ s, f x ≤ ∏ᶠ x ∈ s, g x := by
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simp
  · rw [geomMean, geomMean,
      Real.rpow_le_rpow_iff (finprod_cond_nonneg hf) (finprod_cond_nonneg hg)
        (inv_pos.2 (Nat.cast_pos.2 ((ncard_pos hs).2 hne)))]

/-- The geometric mean is monotone on functions that are nonnegative on `s`. Over an infinite set
both means are `1` by convention. -/
@[gcongr]
theorem geomMean_mono (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    s.geomMean f ≤ s.geomMean g := by
  obtain hs | hs := s.finite_or_infinite
  · rw [geomMean_le_geomMean_iff hs hf fun x hx ↦ (hf x hx).trans (hfg x hx),
      finprod_mem_eq_finite_toFinset_prod _ hs, finprod_mem_eq_finite_toFinset_prod _ hs]
    exact Finset.prod_le_prod₀ (fun x hx ↦ hf x (hs.mem_toFinset.1 hx))
      fun x hx ↦ hfg x (hs.mem_toFinset.1 hx)
  · rw [hs.geomMean, hs.geomMean]

/-- The inequality of the geometric and the arithmetic mean, over a finite nonempty set. -/
theorem geomMean_le_arith_mean (hs : s.Finite) (hne : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x) :
    s.geomMean f ≤ (∑ᶠ x ∈ s, f x) / s.ncard := by
  rw [geomMean, finprod_mem_eq_finite_toFinset_prod _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
    ncard_eq_toFinset_card s hs]
  simpa using Real.geom_mean_le_arith_mean hs.toFinset (fun _ ↦ 1) f (by simp) (by simpa using hne)
    (by simpa using hf)

/-- If the quotients `f x / g x` have arithmetic mean at most `1` over `s`, then the geometric mean
of `f` is at most that of `g`. Over an infinite set both means are `1` by convention. -/
theorem geomMean_le_geomMean_of_finsum_div_le (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 < g x)
    (hsum : ∑ᶠ x ∈ s, f x / g x ≤ s.ncard) : s.geomMean f ≤ s.geomMean g := by
  obtain hs | hs := s.finite_or_infinite
  swap
  · rw [hs.geomMean, hs.geomMean]
  obtain rfl | hne := s.eq_empty_or_nonempty
  · rw [geomMean_empty, geomMean_empty]
  rw [← div_le_one (geomMean_pos hg), ← geomMean_div fun x hx ↦ (hg x hx).le]
  exact (geomMean_le_arith_mean hs hne fun x hx ↦ div_nonneg (hf x hx) (hg x hx).le).trans
    (div_le_one_of_le₀ hsum (Nat.cast_nonneg _))

/-- The number of elements of a finite set is at most the number of values of a function on it,
times the geometric mean of the sizes of its fibres. For an infinite set the left side is `0` by
convention, and the bound holds trivially. -/
theorem ncard_le_ncard_image_mul_geomMean (s : Set α) (f : α → β) :
    (s.ncard : ℝ) ≤
      (f '' s).ncard * s.geomMean fun x ↦ ({y ∈ s | f y = f x}.ncard : ℝ) := by
  classical
  obtain hs | hs := s.finite_or_infinite
  swap
  · simp [hs.geomMean, hs.ncard]
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simp
  have hpos : ∀ x ∈ s, (0 : ℝ) < {y ∈ s | f y = f x}.ncard := fun x hx ↦
    Nat.cast_pos.2 ((ncard_pos (hs.subset (sep_subset _ _))).2 ⟨x, hx, rfl⟩)
  -- The inverse sizes of the fibres add up to `1` over each fibre.
  have hsum : ∑ᶠ x ∈ s, ({y ∈ s | f y = f x}.ncard : ℝ)⁻¹ = (f '' s).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hs,
      Finset.sum_comp (fun c ↦ ({y ∈ s | f y = c}.ncard : ℝ)⁻¹) f,
      ncard_eq_toFinset_card _ (hs.image f), Finite.toFinset_image f hs, Finset.card_eq_sum_ones,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    have hfib : (hs.toFinset.filter (f · = f x)).card = {y ∈ s | f y = f x}.ncard := by
      rw [← ncard_coe_finset, Finset.coe_filter]
      simp
    simp [hfib, (hpos x (by simpa using hx)).ne']
  have hmean := geomMean_le_arith_mean hs hne
    (f := fun x ↦ ({y ∈ s | f y = f x}.ncard : ℝ)⁻¹) fun x hx ↦ (inv_pos.2 (hpos x hx)).le
  rwa [geomMean_inv fun x hx ↦ (hpos x hx).le, hsum, inv_le_iff_one_le_mul₀ (geomMean_pos hpos),
    div_mul_eq_mul_div, one_le_div (Nat.cast_pos.2 (hne.ncard_pos hs))] at hmean

end Set
