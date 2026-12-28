module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
import FlagsFaces.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivatives and gradients of convex functions

The graph of a convex function lies above its tangent hyperplanes. In finite dimension, a convex
function is differentiable at each point at which its derivative is continuous. The derivative and
the gradient are `0` by convention where the function is not differentiable, so continuity of the
derivative does not include differentiability by its definition.

The gradient of a convex function is monotone, and strictly so for a strictly convex function. Where
it does not increase from `x` to `y`, the function is affine on the segment from `x` to `y`, and its
second derivative at `x` vanishes in the direction `y - x`.

## Main statements

* `ConvexOn.add_apply_sub_le_of_hasFDerivWithinAt`, `ConvexOn.add_inner_gradient_le`: the tangent
  hyperplane lies below the graph.
* `ConvexOn.inner_gradient_sub_nonneg`, `StrictConvexOn.inner_gradient_sub_pos`: the gradient is
  monotone, or strictly monotone.
* `ConvexOn.hasFDerivAt_lineMap_of_le`: the derivative is constant along a segment on which the
  graph meets a tangent hyperplane.
* `ConvexOn.fderiv_fderiv_apply_sub_eq_zero_of_le`,
  `ConvexOn.fderiv_gradient_apply_sub_eq_zero_of_inner_nonpos`: the second derivative vanishes in
  the direction of such a segment.
* `ConvexOn.frequently_differentiableAt`: in finite dimension, a convex function is differentiable
  at points arbitrarily close to a given one.
* `ConvexOn.differentiableAt_of_continuousAt_fderiv`,
  `ConvexOn.differentiableAt_of_continuousAt_gradient`: a convex function is differentiable where
  its derivative, or its gradient, is continuous.
-/

public section

open Filter Set
open scoped Gradient RealInnerProductSpace Topology

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {x y : E}

/-- The graph of a convex function on `s` lies above its tangent hyperplane at a point of `s` at
which the function is differentiable within `s`. -/
theorem ConvexOn.add_apply_sub_le_of_hasFDerivWithinAt {f' : E →L[ℝ] ℝ} (hf : ConvexOn ℝ s f)
    (hx : x ∈ s) (hy : y ∈ s) (hf' : HasFDerivWithinAt f f' s x) : f x + f' (y - x) ≤ f y := by
  have hderiv : HasDerivWithinAt (f ∘ AffineMap.lineMap (k := ℝ) x y) (f' (y - x))
      (AffineMap.lineMap (k := ℝ) x y ⁻¹' s) 0 := by
    refine HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (t := s) ?_
      AffineMap.hasDerivWithinAt_lineMap (mapsTo_preimage _ _)
    simpa using hf'
  have hslope := (hf.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)).le_slope_of_hasDerivWithinAt
    (by simpa using hx) (by simpa using hy) one_pos hderiv
  simp only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero, sub_zero, div_one] at hslope
  linarith

/-- Let `f` be convex on a neighbourhood `s` of `x`. If the graph of `f` meets its tangent
hyperplane at `x` again over a point `y` of `s`, then `f` has the same derivative as at `x` at each
point of the segment from `x` to `y`, the end `y` excepted. -/
theorem ConvexOn.hasFDerivAt_lineMap_of_le {f' : E →L[ℝ] ℝ} (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hy : y ∈ s) (hf' : HasFDerivAt f f' x) (h : f y ≤ f x + f' (y - x)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : HasFDerivAt f f' (AffineMap.lineMap x y t) := by
  have ht' : 0 < 1 - t := sub_pos.2 ht.2
  set w : E := AffineMap.lineMap x y t with hw
  -- Near `w`, the function lies between its tangent at `x` and the function `g`, which is `f` near
  -- `x`, contracted towards `y`. Both have the derivative `f'` at `w`.
  let u (z : E) : E := x + (1 - t)⁻¹ • (z - w)
  let g (z : E) : ℝ := (1 - t) * f (u z) + t * f y
  have huw : u w = x := by simp [u]
  have hu : HasFDerivAt u ((1 - t)⁻¹ • .id ℝ E) w :=
    (((hasFDerivAt_id w).sub_const w).const_smul (1 - t)⁻¹).const_add x
  have hg : HasFDerivAt g f' w := by
    rw [← huw] at hf'
    refine (((hf'.comp w hu).const_mul (1 - t)).add_const (t * f y)).congr_fderiv ?_
    ext v
    simp [ht'.ne']
  have hcombo (z : E) : (1 - t) • u z + t • y = z := by
    simp only [u, hw, AffineMap.lineMap_apply_module, smul_add, smul_inv_smul₀ ht'.ne']
    module
  have hwx : f' (w - x) = t * f' (y - x) := by
    simp [hw, AffineMap.lineMap_apply, map_sub]
  have hgw : g w ≤ f x + f' (w - x) := by
    simp only [g, huw, hwx]
    linarith [mul_le_mul_of_nonneg_left h ht.1]
  refine .of_isLittleO (Asymptotics.IsBigO.trans_isLittleO (.of_bound' ?_) hg.isLittleO)
  have hus : ∀ᶠ z in 𝓝 w, u z ∈ s := hu.continuousAt.eventually_mem (by rwa [huw])
  have hxs := mem_of_mem_nhds hs
  have hws : u w ∈ s := by rwa [huw]
  have hmem {z : E} (hz : u z ∈ s) : z ∈ s := by
    simpa [hcombo] using hf.1 hz hy ht'.le ht.1 (sub_add_cancel 1 t)
  have hle {z : E} (hz : u z ∈ s) : f z ≤ g z := by
    simpa [hcombo] using hf.2 hz hy ht'.le ht.1 (sub_add_cancel 1 t)
  have hge {z : E} (hz : u z ∈ s) : f x + f' (z - x) ≤ f z :=
    hf.add_apply_sub_le_of_hasFDerivWithinAt hxs (hmem hz) hf'.hasFDerivWithinAt
  filter_upwards [hus] with z hz
  have hsplit : f' (z - x) = f' (z - w) + f' (w - x) := by rw [← map_add, sub_add_sub_cancel]
  have hlower := hge hz
  have hlower' := hge hws
  have hupper := hle hws
  rw [Real.norm_of_nonneg (by linarith)]
  exact le_trans (by linarith [hle hz]) (Real.le_norm_self _)

/-- Let `f` be convex on a neighbourhood `s` of `x`. If the graph of `f` meets its tangent
hyperplane at `x` again over a point `y` of `s`, then the second derivative of `f` at `x` vanishes
in the direction `y - x`. Where `fderiv ℝ f` is not differentiable at `x`, this holds by
convention. -/
theorem ConvexOn.fderiv_fderiv_apply_sub_eq_zero_of_le (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hy : y ∈ s) (hfx : DifferentiableAt ℝ f x) (h : f y ≤ f x + fderiv ℝ f x (y - x)) :
    fderiv ℝ (fderiv ℝ f) x (y - x) = 0 := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
  · have hline : HasDerivWithinAt (fun t : ℝ ↦ fderiv ℝ f (AffineMap.lineMap x y t))
        (fderiv ℝ (fderiv ℝ f) x (y - x)) (Ici 0) 0 := by
      refine HasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) ?_ AffineMap.hasDerivWithinAt_lineMap
      simpa using hd.hasFDerivAt
    have hconst : HasDerivWithinAt (fun t : ℝ ↦ fderiv ℝ f (AffineMap.lineMap x y t)) 0
        (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) _ (fderiv ℝ f x)).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ico_mem_nhdsGE one_pos] with t ht
      exact (hf.hasFDerivAt_lineMap_of_le hs hy hfx.hasFDerivAt h ht).fderiv
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hline hconst
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- A convex function on a neighbourhood of a point `x` of a finite-dimensional space is
differentiable at points arbitrarily close to `x`, by Rademacher's theorem. -/
theorem ConvexOn.frequently_differentiableAt [FiniteDimensional ℝ E] (hf : ConvexOn ℝ s f)
    (hs : s ∈ 𝓝 x) : ∃ᶠ z in 𝓝 x, DifferentiableAt ℝ f z := by
  obtain ⟨K, t, ht, hK⟩ := hf.locallyLipschitzOn_interior (mem_interior_iff_mem_nhds.2 hs)
  rw [nhdsWithin_eq_nhds.2 (interior_mem_nhds.2 hs)] at ht
  have hdense : Dense {z | z ∈ t → DifferentiableWithinAt ℝ f t z} := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    exact MeasureTheory.Measure.dense_of_ae (μ := (Module.Basis.ofVectorSpace ℝ E).addHaar)
      hK.ae_differentiableWithinAt_of_mem
  refine ((mem_closure_iff_frequently.1 (hdense x)).and_eventually
    (eventually_mem_nhds_iff.2 ht)).mono fun z hz ↦ ?_
  exact (hz.1 (mem_of_mem_nhds hz.2)).differentiableAt hz.2

/-- The tangent inequality at a point at which the derivative is continuous: it is the limit of the
tangent inequalities at the points of differentiability near `x`. That `f` is differentiable at `x`
is not assumed, and `ConvexOn.differentiableAt_of_continuousAt_fderiv` deduces it from this. -/
private theorem ConvexOn.add_fderiv_apply_sub_le_of_continuousAt [FiniteDimensional ℝ E]
    (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x) (hy : y ∈ s) (hf' : ContinuousAt (fderiv ℝ f) x) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  have hcont := hf.continuousOn_interior.continuousAt (interior_mem_nhds.2 hs)
  have hlim : ContinuousAt (fun z ↦ f z + fderiv ℝ f z (y - z)) x :=
    hcont.add (hf'.clm_apply (by fun_prop))
  exact le_of_tendsto_of_frequently hlim <|
    ((hf.frequently_differentiableAt hs).and_eventually hs).mono fun z hz ↦
      hf.add_apply_sub_le_of_hasFDerivWithinAt hz.2 hy hz.1.hasFDerivAt.hasFDerivWithinAt

/-- A convex function on a neighbourhood of a point of a finite-dimensional space is differentiable
at this point if its derivative is continuous there. The derivative is `0` by convention where the
function is not differentiable. -/
theorem ConvexOn.differentiableAt_of_continuousAt_fderiv [FiniteDimensional ℝ E]
    (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x) (hf' : ContinuousAt (fderiv ℝ f) x) :
    DifferentiableAt ℝ f x := by
  refine HasFDerivAt.differentiableAt (f' := fderiv ℝ f x) (.of_isLittleO ?_)
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  have hclose : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hf' ε hε
  filter_upwards [hclose.eventually_nhds, eventually_mem_nhds_iff.2 hs] with w hw hsw
  have hlower := hf.add_fderiv_apply_sub_le_of_continuousAt hs (mem_of_mem_nhds hsw) hf'
  -- The upper bound holds at the points of differentiability near `w`, by the tangent inequality
  -- there, hence at `w`.
  have hupper : f w - f x - fderiv ℝ f x (w - x) ≤ ε * ‖w - x‖ := by
    have hcont := hf.continuousOn_interior.continuousAt (interior_mem_nhds.2 hsw)
    have hlim : ContinuousAt (fun z ↦ f z - f x - fderiv ℝ f x (z - x)) w :=
      (hcont.sub continuousAt_const).sub (by fun_prop)
    have hlim' : ContinuousAt (fun z ↦ ε * ‖z - x‖) w := by fun_prop
    refine le_of_tendsto_of_tendsto_of_frequently hlim hlim' <|
      ((hf.frequently_differentiableAt hsw).and_eventually (hw.and hsw)).mono ?_
    rintro z ⟨hz, hzε, hzs⟩
    have hzx := hf.add_apply_sub_le_of_hasFDerivWithinAt hzs (mem_of_mem_nhds hs)
      hz.hasFDerivAt.hasFDerivWithinAt
    rw [← neg_sub z x, map_neg] at hzx
    calc f z - f x - fderiv ℝ f x (z - x)
        ≤ (fderiv ℝ f z - fderiv ℝ f x) (z - x) := by
          rw [sub_apply]
          linarith
      _ ≤ ε * ‖z - x‖ := (le_abs_self _).trans (ContinuousLinearMap.le_of_opNorm_le _ hzε.le _)
  rwa [Real.norm_of_nonneg (by linarith)]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E}
  {f : E → ℝ} {x y : E}

/-- The graph of a convex function lies above its tangent hyperplane at a point of
differentiability, written with the gradient. -/
theorem ConvexOn.add_inner_gradient_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : DifferentiableAt ℝ f x) : f x + ⟪∇ f x, y - x⟫ ≤ f y := by
  rw [inner_gradient_left]
  exact hf.add_apply_sub_le_of_hasFDerivWithinAt hx hy hfx.hasFDerivAt.hasFDerivWithinAt

/-- The gradient of a convex function is monotone on the points of differentiability. -/
theorem ConvexOn.inner_gradient_sub_nonneg (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y) :
    0 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
  have hxy := hf.add_inner_gradient_le hx hy hfx
  have hyx := hf.add_inner_gradient_le hy hx hfy
  simp only [inner_sub_left, inner_sub_right] at hxy hyx ⊢
  linarith

/-- The gradient of a strictly convex function is strictly monotone on the points of
differentiability. -/
theorem StrictConvexOn.inner_gradient_sub_pos (hf : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y) (hne : x ≠ y) :
    0 < ⟪∇ f x - ∇ f y, x - y⟫ := by
  have hmid := hf.2 hx hy hne one_half_pos one_half_pos (add_halves (1 : ℝ))
  have hmem := hf.1 hx hy one_half_pos.le one_half_pos.le (add_halves (1 : ℝ))
  have hxm := hf.convexOn.add_inner_gradient_le hx hmem hfx
  have hym := hf.convexOn.add_inner_gradient_le hy hmem hfy
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
    smul_eq_mul] at hmid hxm hym ⊢
  linarith

/-- Let `f` be convex on a neighbourhood `s` of `x`, and differentiable at `x` and at a point `y` of
`s`. If the gradient of `f` does not increase from `x` to `y` in the direction `y - x`, then the
derivative of the gradient at `x` vanishes in this direction. Where the gradient is not
differentiable at `x`, this holds by convention. -/
theorem ConvexOn.fderiv_gradient_apply_sub_eq_zero_of_inner_nonpos (hf : ConvexOn ℝ s f)
    (hs : s ∈ 𝓝 x) (hy : y ∈ s) (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y)
    (h : ⟪∇ f y - ∇ f x, y - x⟫ ≤ 0) : fderiv ℝ (∇ f) x (y - x) = 0 := by
  have hyx := hf.add_inner_gradient_le hy (mem_of_mem_nhds hs) hfy
  rw [← neg_sub y x, inner_neg_right] at hyx
  rw [inner_sub_left] at h
  have hzero := hf.fderiv_fderiv_apply_sub_eq_zero_of_le hs hy hfx <| by
    rw [← inner_gradient_left]
    linarith
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_fderiv_gradient_left, hzero, zero_apply, inner_zero_left]

end InnerProductSpace

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E} {f : E → ℝ} {x : E}

/-- A convex function on a neighbourhood of a point of a finite-dimensional space is differentiable
at this point if its gradient is continuous there. The gradient is `0` by convention where the
function is not differentiable. -/
theorem ConvexOn.differentiableAt_of_continuousAt_gradient (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hf' : ContinuousAt (∇ f) x) : DifferentiableAt ℝ f x := by
  refine hf.differentiableAt_of_continuousAt_fderiv hs ?_
  rw [← toDual_comp_gradient]
  exact (InnerProductSpace.toDual ℝ E).continuous.continuousAt.comp hf'

end FiniteDimensional
