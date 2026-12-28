module

public import Mathlib.Analysis.Convex.Topology

/-!
# Interior points of symmetric convex sets

## Main statements

* `Convex.zero_mem_interior_of_neg_mem`: a convex set that is symmetric about `0` and has an
  interior point has `0` as an interior point.
-/

public section

open Filter Topology

/-- If a convex set `s` with `-s ⊆ s` has an interior point, then `0` is an interior point
of `s`. The scalar multiplication need not be continuous. -/
theorem Convex.zero_mem_interior_of_neg_mem {𝕜 E : Type*} [Semifield 𝕜] [PartialOrder 𝕜]
    [PosMulReflectLT 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousNeg E] {s : Set E} (hs : Convex 𝕜 s)
    (hneg : ∀ x ∈ s, -x ∈ s) (hne : (interior s).Nonempty) : 0 ∈ interior s := by
  obtain ⟨c, hc⟩ := hne
  rw [mem_interior_iff_mem_nhds] at hc ⊢
  have hadd : Tendsto (fun w : E ↦ c + w) (𝓝 0) (𝓝 c) :=
    (continuous_const_add c).tendsto' 0 c (add_zero c)
  have hsub : Tendsto (fun w : E ↦ c + -w) (𝓝 0) (𝓝 c) :=
    hadd.comp (continuous_neg.tendsto' 0 0 neg_zero)
  filter_upwards [hadd hc, hsub hc] with w hw₁ hw₂
  -- `w` is the midpoint of `c + w` and `-(c - w)`
  have hmid : c + w + -(c + -w) = w + w := by abel
  have hmem := hs hw₁ (hneg _ hw₂) one_half_pos.le one_half_pos.le (add_halves 1)
  rwa [← smul_add, hmid, smul_add, ← add_smul, add_halves, one_smul] at hmem
