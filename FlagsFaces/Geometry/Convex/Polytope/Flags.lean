module

public import Challenge.FlagsAndFaces
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Geometry.Convex.Polytope.FaceLattice
import FlagsFaces.Order.FaceLattice.Flags
import FlagsFaces.Order.FaceLattice.FlagsRecursion
import Mathlib.Order.Fin.Basic

/-!
# Complete flags of a convex polytope

This file holds the basic facts on the number `F(P)` of the complete flags of a set `P` in a real
vector space, `Convex.numFlags P`, and compares them with the complete flags of the ordered set of
the faces of `P`.

## Main statements

* `Convex.bijOn_rankFlags_completeFlags`, `Convex.numFlags_eq_ncard_rankFlags`: the complete flags
  of `P` correspond to the complete flags of the ordered set of its faces, from `∅` to `P`.
* `Convex.numFlags_empty`, `Convex.numFlags_eq_one`: the empty set has no complete flag, and a
  nonempty set of dimension `0` has one.
* `Convex.numFlags_image`: an injective affine map keeps the number of the complete flags.
* `Convex.IsPolytope.numFlags_pos`: a polytope has a complete flag.
* `Convex.IsPolytope.meanAbundance_zero_polytopeDim_add_one`: the mean flag abundance `F_{0,r}` of
  the faces of a polytope of rank `r = dim P + 1` is `F(P) / r!`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open scoped Nat

namespace Convex

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {P : Set V}

/-- Leaving out the empty face turns the complete flags of the faces from `∅` to `P` into the
complete flags of `P`. For `P = ∅` this fails: the constant sequence is a complete flag of the
faces, and `P` has no complete flag. -/
theorem bijOn_rankFlags_completeFlags (hP : P.Nonempty) :
    Set.BijOn (fun (C : ℕ → Face P) (i : Fin (polytopeDim P + 1)) ↦ (C (i + 1) : Set V))
      (Order.rankFlags faceRank (⊥ : Face P) ⊤) (completeFlags P) := by
  have hbot : faceRank (⊥ : Face P) = 0 := faceRank_bot
  have htop := faceRank_top hP
  refine ⟨fun C hC ↦ ⟨fun i ↦ ?_, ?_, ?_⟩, fun C hC C' hC' heq ↦ ?_,
    fun F ⟨hF, hmono, hFlast⟩ ↦ ?_⟩
  · have hrk := Order.rk_apply_of_mem_rankFlags hC (i := i + 1) (by lia)
    have hne : (C (i + 1) : Set V).Nonempty := Face.nonempty_iff_ne_bot.2 fun h ↦ by
      rw [h] at hrk
      lia
    have hdim : polytopeDim (C (i + 1) : Set V) = i := by
      rw [faceRank_of_nonempty hne] at hrk
      lia
    exact ⟨(C (i + 1)).2, hne, hdim⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    simpa using Order.apply_lt_apply_add_one_of_mem_rankFlags hC (i := i + 1) (by lia)
  · simp [Order.apply_eq_of_mem_rankFlags hC (i := polytopeDim P + 1) (by lia), Face.coe_top]
  · funext n
    obtain _ | n := n
    · rw [Order.apply_zero_of_mem_rankFlags hC, Order.apply_zero_of_mem_rankFlags hC']
    obtain hn | hn := lt_or_ge n (polytopeDim P + 1)
    · exact Subtype.ext (congrFun heq ⟨n, hn⟩)
    · rw [Order.apply_eq_of_mem_rankFlags hC (by lia),
        Order.apply_eq_of_mem_rankFlags hC' (by lia)]
  · let C : ℕ → Face P := fun
      | 0 => ⊥
      | n + 1 => ⟨F ⟨min n (polytopeDim P), by lia⟩, (hF _).1⟩
    have hC (n : ℕ) : (C (n + 1) : Set V) = F ⟨min n (polytopeDim P), by lia⟩ := by simp [C]
    have hne (n : ℕ) : (C (n + 1) : Set V).Nonempty := by
      rw [hC]
      exact (hF _).2.1
    refine ⟨C, Order.mem_rankFlags.2 ⟨by simp [C], fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
    · obtain _ | i := i
      · simpa [C] using bot_lt_iff_ne_bot.2 (Face.nonempty_iff_ne_bot.1 (hne 0))
      · rw [← Subtype.coe_lt_coe, hC, hC]
        exact hmono (Fin.mk_lt_mk.2 (by lia))
    · rw [faceRank_of_nonempty (hne i), hC, (hF _).2.2, hbot]
      dsimp
      lia
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by lia)
      have hn : min n (polytopeDim P) = polytopeDim P := by lia
      exact Subtype.ext ((hC n).trans
        ((congrArg F (Fin.ext hn)).trans (hFlast.trans Face.coe_top.symm)))
    · funext i
      have hi : min (i : ℕ) (polytopeDim P) = i := by lia
      exact (hC i).trans (congrArg F (Fin.ext hi))

/-- The complete flags of a nonempty set `P` are as many as the complete flags of its faces from `∅`
to `P`. -/
theorem numFlags_eq_ncard_rankFlags (hP : P.Nonempty) :
    numFlags P = (Order.rankFlags faceRank (⊥ : Face P) ⊤).ncard := by
  rw [numFlags_eq_ncard_completeFlags, (bijOn_rankFlags_completeFlags hP).ncard_eq]

/-- The empty set has no complete flag, since the faces in a complete flag are nonempty. -/
@[simp]
theorem numFlags_empty : numFlags (∅ : Set V) = 0 := by
  have hempty : completeFlags (∅ : Set V) = ∅ := Set.eq_empty_of_forall_notMem fun F hF ↦
    (hF.1 0).2.1.ne_empty (Set.subset_empty_iff.1 (hF.1 0).1.subset)
  rw [numFlags_eq_ncard_completeFlags, hempty, Set.ncard_empty]

/-- A nonempty set of dimension `0` has exactly one complete flag. This includes a set whose affine
hull has infinite dimension, by the convention of `Module.finrank`. -/
theorem numFlags_eq_one (hP : P.Nonempty) (hdim : polytopeDim P = 0) : numFlags P = 1 := by
  have hlt : (⊥ : Face P) < ⊤ :=
    bot_lt_iff_ne_bot.2 (Face.nonempty_iff_ne_bot.1 (by rwa [Face.coe_top]))
  rw [numFlags_eq_ncard_rankFlags hP, Order.rankFlags_eq_singleton hlt
    (by rw [faceRank_top hP, faceRank_bot, hdim]), Set.ncard_singleton]

/-- An injective affine map keeps the number of the complete flags. -/
theorem numFlags_image {f : V →ᵃ[ℝ] W} (hf : Function.Injective f) :
    numFlags (f '' P) = numFlags P := by
  have hdim := polytopeDim_image hf P
  suffices h : Set.BijOn (fun (F : Fin (polytopeDim P + 1) → Set V)
      (i : Fin (polytopeDim (f '' P) + 1)) ↦ f '' F (Fin.cast (by rw [hdim]) i))
      (completeFlags P) (completeFlags (f '' P)) by
    rw [numFlags_eq_ncard_completeFlags, numFlags_eq_ncard_completeFlags, h.ncard_eq]
  refine ⟨fun F ⟨hF, hmono, hlast⟩ ↦ ⟨fun i ↦ ?_,
    fun i j hij ↦ hf.image_strictMono (hmono (by simpa)),
    congrArg (f '' ·) ((congrArg F (Fin.ext hdim)).trans hlast)⟩, fun F _ G _ hFG ↦ ?_,
    fun G ⟨hG, hmono, hlast⟩ ↦ ?_⟩
  · obtain ⟨hface, hne, hrk⟩ := hF (Fin.cast (by rw [hdim]) i)
    exact ⟨hface.image hf, hne.image f, (polytopeDim_image hf _).trans hrk⟩
  · exact funext fun i ↦ hf.image_injective (congrFun hFG (Fin.cast (by rw [hdim]) i))
  · have himage (i) : f '' (f ⁻¹' G i) = G i :=
      Set.image_preimage_eq_of_subset ((hG i).1.subset.trans (Set.image_subset_range f P))
    refine ⟨fun i ↦ f ⁻¹' G (Fin.cast (by rw [hdim]) i), ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩,
      funext fun i ↦ himage i⟩
    · obtain ⟨hface, hne, hrk⟩ := hG (Fin.cast (by rw [hdim]) i)
      rw [← himage] at hface hne hrk
      exact ⟨(isFace_image_iff hf).1 hface, Set.image_nonempty.1 hne,
        (polytopeDim_image hf _).symm.trans hrk⟩
    · refine (hf.injOn.image_ssubset_image_iff (Set.subset_univ _) (Set.subset_univ _)).1 ?_
      rw [himage, himage]
      exact hmono (by simpa)
    · refine hf.image_injective ((himage _).trans ?_)
      exact (congrArg G (Fin.ext hdim.symm)).trans hlast

/-- A polytope has a complete flag. -/
theorem IsPolytope.numFlags_pos (hP : IsPolytope P) : 0 < numFlags P := by
  have hfin := hP.finite_face
  rw [numFlags_eq_ncard_rankFlags hP.nonempty]
  exact hP.isThinLattice_faceRank.ncard_rankFlags_pos bot_le

/-- Bondarenko and Poliakova, Section 2, p. 3, after the definition of the flag abundance:
`F_{0,r} = F(P) / r!` for a convex polytope `P` of rank `r = dim P + 1`. The equation `F_{a,a} = 1`
beside it is `Order.meanAbundance_self`. -/
theorem IsPolytope.meanAbundance_zero_polytopeDim_add_one (hP : IsPolytope P) :
    Order.meanAbundance (faceRank (P := P)) 0 (polytopeDim P + 1) =
      (numFlags P : ℝ) / ((polytopeDim P + 1)! : ℝ) := by
  have hflags := numFlags_eq_ncard_rankFlags hP.nonempty
  rw [← faceRank_top hP.nonempty,
    Order.meanAbundance_zero_rk_top_eq_flagAbundance (hflags ▸ hP.numFlags_pos.ne'),
    Order.flagAbundance, ← hflags, faceRank_bot, Nat.sub_zero]

end Convex
