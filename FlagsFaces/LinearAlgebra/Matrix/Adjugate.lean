module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Contractions of the adjugate matrix

Two identities for the adjugate of a square matrix over a commutative ring.

## Main statements

* `Matrix.adjugate_mulVec_dotProduct_vecMul`: `(adj(B) δ) · (u B) = det B (u · δ)`.
* `Matrix.sum_adjugate_updateRow_smul_eq_zero`: the second minors of a matrix, contracted with a
  family that is symmetric in two indices, give zero. This is the algebra behind the fact that the
  adjugate of a Hessian matrix has divergence zero.
-/

public section

namespace Matrix

variable {n R M : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The identity `(adj(B) δ) · (u B) = det B (u · δ)`. -/
theorem adjugate_mulVec_dotProduct_vecMul (B : Matrix n n R) (u δ : n → R) :
    (B.adjugate *ᵥ δ) ⬝ᵥ (u ᵥ* B) = B.det * (u ⬝ᵥ δ) := by
  rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The second minors of a matrix change sign when two columns are exchanged, and vanish when the
two columns agree. So their contraction with a family that is symmetric in these two indices is
zero. The second minor for the rows `j`, `l` and the columns `k`, `m` is written as the entry
`(m, l)` of the adjugate of `B` with its row `j` replaced by the `k`-th basis vector. The sum runs
over the rows `l ≠ j`, and only for these rows is the family assumed to be symmetric. -/
theorem sum_adjugate_updateRow_smul_eq_zero [AddCommGroup M] [Module R M] (B : Matrix n n R)
    (c : n → n → n → M) (j : n) (hc : ∀ l ≠ j, ∀ m k, c l m k = c l k m) :
    ∑ k, ∑ l ∈ Finset.univ.erase j, ∑ m,
      (B.updateRow j (Pi.single k 1)).adjugate m l • c l m k = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hmem ↦ ?_
  have hl : l ≠ j := Finset.ne_of_mem_erase hmem
  have hswap (k m : n) : (B.updateRow j (Pi.single k 1)).adjugate m l =
      -(B.updateRow j (Pi.single m 1)).adjugate k l := by
    have hperm : (B.updateRow j (Pi.single k 1)).updateRow l (Pi.single m 1) =
        ((B.updateRow j (Pi.single m 1)).updateRow l (Pi.single k 1)).submatrix
          (Equiv.swap l j) id := by
      ext a b
      rcases eq_or_ne a l with rfl | hal
      · simp [updateRow_ne (Ne.symm hl)]
      rcases eq_or_ne a j with rfl | haj
      · simp [updateRow_ne hal]
      · simp [updateRow_ne hal, updateRow_ne haj, Equiv.swap_apply_of_ne_of_ne hal haj]
    rw [adjugate_apply, adjugate_apply, hperm, det_permute, Equiv.Perm.sign_swap hl]
    simp
  have hdiag (k : n) : (B.updateRow j (Pi.single k 1)).adjugate k l = 0 := by
    rw [adjugate_apply]
    refine det_zero_of_row_eq hl ?_
    rw [updateRow_self, updateRow_ne (Ne.symm hl), updateRow_self]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ ↦ x.swap) (fun x _ ↦ ?_) (fun x _ hx hswap ↦ hx ?_)
    (fun _ _ ↦ Finset.mem_univ _) fun x _ ↦ x.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, hswap x.1 x.2, hc l hl x.2 x.1, neg_smul, neg_add_cancel]
  · have hx' : x.2 = x.1 := congrArg Prod.fst hswap
    rw [hx', hdiag, zero_smul]

end Matrix
