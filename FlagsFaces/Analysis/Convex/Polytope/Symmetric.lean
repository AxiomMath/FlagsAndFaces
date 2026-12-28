module

public import Challenge.FlagsAndFaces
import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Lower
import FlagsFaces.Analysis.Convex.Polytope.VolumeProduct.Upper
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Geometry.Convex.Polytope.FlagBound
import FlagsFaces.Geometry.Convex.Polytope.Flags
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flags and faces of centrally symmetric convex polytopes

A polytope `P` is centrally symmetric about `c` if `2 • c - x ∈ P` for every `x ∈ P`.

## Main statements

* `Convex.IsPolytope.pi_div_two_pow_le_numFlags_div_factorial`: a centrally symmetric `d`-polytope
  has at least `(π / 2) ^ d * d!` complete flags. The bounds on the volume product give this for a
  polytope of full dimension in Euclidean space with centre `0`, and an injective affine map
  carries it over to any real vector space and any centre.
* `Convex.IsPolytope.rpow_le_numFaces`: a centrally symmetric `d`-polytope has at least
  `(3 √3 π) ^ (d / 4)` nonempty faces.
* `Convex.symmetricFaceBound`: Corollary 1 of the source.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open scoped Nat

universe u

namespace Convex

/-- The case of `IsPolytope.pi_div_two_pow_le_numFlags_div_factorial` for a polytope `P = -P` of
full dimension `d` in Euclidean space. For `d ≥ 1` it follows from the two bounds on the volume
product; for `d = 0` the polytope is a point with one flag, and both sides are `1`. -/
private theorem IsPolytope.pi_div_two_pow_le_numFlags_div_factorial_of_neg_mem {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) (hd : polytopeDim P = d)
    (hsymm : ∀ x ∈ P, -x ∈ P) : (Real.pi / 2) ^ d ≤ (numFlags P : ℝ) / (d ! : ℝ) := by
  obtain rfl | hd1 := Nat.eq_zero_or_pos d
  · simpa using Nat.one_le_iff_ne_zero.2 hP.numFlags_pos.ne'
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((volumeProductLowerBound d P hd1 hP hd hsymm).trans
      (volumeProductUpperBound d P hd1 hP hd hsymm))
  have hfac : (0 : ℝ) < d ! := by positivity
  rw [div_le_div_iff₀ hfac (by positivity)] at h
  rw [div_pow, div_le_div_iff₀ (by positivity) hfac]
  refine le_of_mul_le_mul_right ?_ hfac
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}

/-- A polytope `P` of dimension `d` is the image of a polytope of dimension `d` in Euclidean space
of dimension `d` under an injective affine map, which takes the origin to a given point of `P`. -/
private theorem IsPolytope.exists_affineMap (hP : IsPolytope P) {c : V} (hc : c ∈ P) :
    ∃ f : EuclideanSpace ℝ (Fin (polytopeDim P)) →ᵃ[ℝ] V, Function.Injective f ∧ f 0 = c ∧
      f '' (f ⁻¹' P) = P ∧ IsPolytope (f ⁻¹' P) ∧ polytopeDim (f ⁻¹' P) = polytopeDim P := by
  obtain ⟨S, hS⟩ := (isPolytope_iff.1 hP).2
  have hfin := hP.finiteDimensional_vectorSpan_of_subset subset_rfl
  let e : EuclideanSpace ℝ (Fin (polytopeDim P)) ≃ₗ[ℝ] vectorSpan ℝ P :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, polytopeDim])
  let f : EuclideanSpace ℝ (Fin (polytopeDim P)) →ᵃ[ℝ] V :=
    ((vectorSpan ℝ P).subtype ∘ₗ e.toLinearMap).toAffineMap + AffineMap.const ℝ _ c
  have hfe (x) : f x = e x + c := by simp [f]
  have hf : Function.Injective f := fun x y h ↦ by simpa [hfe] using h
  have himage {X : Set V} (hX : X ⊆ P) : f '' (f ⁻¹' X) = X :=
    Set.image_preimage_eq_of_subset fun x hx ↦
      ⟨e.symm ⟨x - c, vsub_mem_vectorSpan ℝ (hX hx) hc⟩, by simp [hfe]⟩
  have hSP : (S : Set V) ⊆ P := hS ▸ subset_convexHull ℝ _
  refine ⟨f, hf, by simp [hfe], himage subset_rfl, isPolytope_iff.2
    ⟨⟨0, by simpa [hfe] using hc⟩, S.preimage f hf.injOn, hf.image_injective ?_⟩, ?_⟩
  · rw [himage subset_rfl, f.image_convexHull, Finset.coe_preimage, himage hSP, hS]
  · rw [← polytopeDim_image hf, himage subset_rfl]

/-- Bondarenko and Poliakova, proof of Corollary 1, p. 2, the first inequality of the last display:
a convex `d`-polytope `P` that is centrally symmetric about some point `c` satisfies
`(π / 2) ^ d ≤ F(P) / d!`. This is more general than the source, which takes `d ≥ 1` and the polar
of `P` about the origin: here the centre `c` is any point, `P` lies in any real vector space, and
`d = 0` is allowed. -/
theorem IsPolytope.pi_div_two_pow_le_numFlags_div_factorial (hP : IsPolytope P) {c : V}
    (hc : ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) :
    (Real.pi / 2) ^ polytopeDim P ≤ (numFlags P : ℝ) / ((polytopeDim P)! : ℝ) := by
  have hcP : c ∈ P := by
    obtain ⟨x, hx⟩ := hP.nonempty
    have hmid : midpoint ℝ x ((2 : ℝ) • c - x) = c := by simp [midpoint_eq_smul_add]
    exact hmid ▸ hP.convex.midpoint_mem hx (hc x hx)
  obtain ⟨f, hf, hf0, himage, hQ, hdim⟩ := hP.exists_affineMap hcP
  have hsymm : ∀ x ∈ f ⁻¹' P, -x ∈ f ⁻¹' P := fun x hx ↦ by
    have hneg : f (-x) = (2 : ℝ) • c - f x := by
      rw [congrFun f.decomp x, congrFun f.decomp (-x)]
      simp only [Pi.add_apply, map_neg, hf0]
      module
    rw [Set.mem_preimage, hneg]
    exact hc _ hx
  have h := hQ.pi_div_two_pow_le_numFlags_div_factorial_of_neg_mem hdim hsymm
  rwa [← numFlags_image hf, himage] at h

/-- The first inequality of Corollary 1 of Bondarenko and Poliakova, p. 2, in every dimension: a
convex `d`-polytope `P` that is centrally symmetric about some point `c` satisfies
`(3 √3 π) ^ (d / 4) ≤ N(P)`. -/
theorem IsPolytope.rpow_le_numFaces (hP : IsPolytope P) {c : V}
    (hc : ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) :
    (3 * √3 * Real.pi) ^ ((polytopeDim P : ℝ) / 4) ≤ (numFaces P : ℝ) := by
  have h := (hP.pi_div_two_pow_le_numFlags_div_factorial hc).trans (flagBound V P hP).2
  rw [le_div_iff₀ (by positivity), ← mul_pow] at h
  refine le_of_pow_le_pow_left₀ four_ne_zero (Nat.cast_nonneg _) ?_
  calc ((3 * √3 * Real.pi) ^ ((polytopeDim P : ℝ) / 4)) ^ 4
      = (3 * √3 * Real.pi) ^ polytopeDim P := by
        rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
          div_mul_cancel₀ _ four_ne_zero, Real.rpow_natCast]
    _ = (Real.pi / 2 * (6 * √3)) ^ polytopeDim P := by ring
    _ ≤ (numFaces P : ℝ) ^ 4 := h

/-- The numerical comparison behind the second inequality of Corollary 1. -/
private theorem pow_lt_three_mul_sqrt_three_mul_pi_rpow {d : ℕ} (hd : 0 < d) :
    (2.01 : ℝ) ^ d < (3 * √3 * Real.pi) ^ ((d : ℝ) / 4) := by
  have h3 : (1.73205 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  calc (2.01 : ℝ) ^ d = ((2.01 : ℝ) ^ 4) ^ ((d : ℝ) / 4) := by
        rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_ofNat, mul_div_cancel₀ _ four_ne_zero,
          Real.rpow_natCast]
    _ < (3 * 1.73205 * 3.1415) ^ ((d : ℝ) / 4) := by gcongr; norm_num
    _ < (3 * √3 * Real.pi) ^ ((d : ℝ) / 4) := by gcongr; exact Real.pi_gt_d4

/-- Bondarenko and Poliakova, **Corollary 1**, p. 2: `N(P) ≥ (3 √3 π) ^ (d / 4) > 2.01 ^ d` for
every centrally symmetric convex `d`-polytope `P` with `d ≥ 1`. The centre may be any point. The
first inequality needs no `d ≥ 1`: see `Convex.IsPolytope.rpow_le_numFaces`. -/
theorem symmetricFaceBound : SymmetricFaceBound.{u} := by
  intro V _ _ P hP hd ⟨c, hc⟩
  exact ⟨hP.rpow_le_numFaces hc, pow_lt_three_mul_sqrt_three_mul_pi_rpow hd⟩

end Convex
