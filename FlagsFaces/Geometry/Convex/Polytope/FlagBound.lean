module

public import Challenge.FlagsAndFaces
import FlagsFaces.Analysis.SpecialFunctions.Multinomial
import FlagsFaces.Geometry.Convex.Polytope.Face
import FlagsFaces.Geometry.Convex.Polytope.FlagAbundance
import FlagsFaces.Geometry.Convex.Polytope.Flags
import FlagsFaces.Geometry.Convex.Polytope.Product
import FlagsFaces.Geometry.Convex.Polytope.Simplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# The bound for the number of complete flags of a convex polytope

The proof of the bound applies inequality (4) of the source to the product of a power of the
polytope with a tetrahedron. The power `P ^ n` is the set `Set.univ.pi fun _ : Fin n ↦ P` of
`Fin n → V`.

## Main statements

* `Convex.isPolytope_univ_pi`: a finite product of polytopes is a polytope.
* `Convex.polytopeDim_univ_pi_const`, `Convex.numFaces_univ_pi_const`,
  `Convex.numFlags_univ_pi_const_div_factorial`: for the `n`-th power of any set `P` the dimension
  is multiplied by `n`, and `N(P)` and `F(P) / d!` are raised to the power `n`.
* `Convex.IsPolytope.four_mul_numFlags_div_factorial_pow_le`: inequality (4) of the source for the
  product of a power of `P` with a tetrahedron.
* `Convex.flagBound`: Theorem 1 of the source.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open Filter Topology
open scoped Nat

universe u

namespace Convex

/-! ### Powers of a polytope -/

/-- The product of finitely many polytopes is a polytope. -/
theorem isPolytope_univ_pi {ι : Type*} [Finite ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] {P : ∀ i, Set (E i)} (hP : ∀ i, IsPolytope (P i)) :
    IsPolytope (Set.univ.pi P) := by
  choose S hS using fun i ↦ (isPolytope_iff.1 (hP i)).2
  refine isPolytope_iff.2 ⟨Set.univ_pi_nonempty_iff.2 fun i ↦ (hP i).nonempty,
    (Set.Finite.pi fun i ↦ (S i).finite_toSet).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, convexHull_pi, funext hS]

section Power

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}

/-- The power `P ^ (n + 1)` is the image of `P ×ˢ P ^ n` under the linear equivalence that puts a
vector in front of a tuple. -/
private theorem image_consLinearEquiv_prod_univ_pi (P : Set V) (n : ℕ) :
    (Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) ↦ V).toLinearMap.toAffineMap ''
      (P ×ˢ Set.univ.pi fun _ : Fin n ↦ P) = Set.univ.pi fun _ : Fin (n + 1) ↦ P := by
  refine (Set.image_subset_iff.2 fun y hy ↦ ?_).antisymm
    fun x hx ↦ ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
  · simpa [Fin.forall_fin_succ] using hy
  · simpa [Fin.forall_fin_succ, Fin.tail] using hx

/-- The rank of the direction of the affine hull of the `n`-th power of a set `P` is `n` times that
for `P`. -/
private theorem rank_vectorSpan_univ_pi_const (P : Set V) (n : ℕ) :
    Module.rank ℝ (vectorSpan ℝ (Set.univ.pi fun _ : Fin n ↦ P)) =
      n * Module.rank ℝ (vectorSpan ℝ P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain rfl | hP := P.eq_empty_or_nonempty
    · rw [Set.univ_pi_empty, vectorSpan_empty, vectorSpan_empty, rank_bot, rank_bot, mul_zero]
    have hQ : (Set.univ.pi fun _ : Fin n ↦ P).Nonempty := Set.univ_pi_nonempty_iff.2 fun _ ↦ hP
    rw [← image_consLinearEquiv_prod_univ_pi, ← AffineMap.map_vectorSpan,
      LinearMap.toAffineMap_linear, LinearEquiv.rank_map_eq, vectorSpan_prod_eq hP hQ,
      (Submodule.prodEquiv _ _).rank_eq, rank_prod', ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- The dimension of the `n`-th power of a set `P` is `n` times that of `P`. (If the affine hull of
`P` has infinite dimension, both sides are `0` by the convention of `Module.finrank`.) -/
theorem polytopeDim_univ_pi_const (P : Set V) (n : ℕ) :
    polytopeDim (Set.univ.pi fun _ : Fin n ↦ P) = n * polytopeDim P := by
  rw [polytopeDim, polytopeDim, Module.finrank, Module.finrank, rank_vectorSpan_univ_pi_const,
    Cardinal.toNat_mul, Cardinal.toNat_natCast]

/-- The `n`-th power of a set `P` has `N(P) ^ n` nonempty faces. -/
theorem numFaces_univ_pi_const (P : Set V) (n : ℕ) :
    numFaces (Set.univ.pi fun _ : Fin n ↦ P) = numFaces P ^ n := by
  induction n with
  | zero =>
    have hne : (Set.univ.pi fun _ : Fin 0 ↦ P).Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun i ↦ i.elim0
    rw [pow_zero, numFaces, Set.ncard_eq_one]
    exact ⟨_, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨isFace_self _, hne⟩, fun _ hF ↦ hF.2.eq_univ.trans hne.eq_univ.symm⟩⟩
  | succ n ih =>
    rw [← image_consLinearEquiv_prod_univ_pi,
      numFaces_image (Fin.consLinearEquiv ℝ fun _ ↦ V).injective, numFaces_prod, ih, pow_succ']

/-- For the `n`-th power of a set `P` of dimension `d`, whose dimension is `n * d`, the number of
complete flags divided by the factorial of the dimension is `(F(P) / d!) ^ n`. (If the affine hull
of a nonempty set `P` has infinite dimension, both sides are `1` by the convention of
`Module.finrank`.) -/
theorem numFlags_univ_pi_const_div_factorial (P : Set V) (n : ℕ) :
    (numFlags (Set.univ.pi fun _ : Fin n ↦ P) : ℝ) / ((n * polytopeDim P)! : ℝ) =
      ((numFlags P : ℝ) / ((polytopeDim P)! : ℝ)) ^ n := by
  induction n with
  | zero =>
    have hne : (Set.univ.pi fun _ : Fin 0 ↦ P).Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun i ↦ i.elim0
    simp [numFlags_eq_one hne ((polytopeDim_univ_pi_const P 0).trans (Nat.zero_mul _))]
  | succ n ih =>
    obtain rfl | hP := P.eq_empty_or_nonempty
    · simp [Set.univ_pi_empty]
    obtain hdim | hdim := (polytopeDim P).eq_zero_or_pos
    · have hne : (Set.univ.pi fun _ : Fin (n + 1) ↦ P).Nonempty :=
        Set.univ_pi_nonempty_iff.2 fun _ ↦ hP
      have hdim' := polytopeDim_univ_pi_const P (n + 1)
      rw [hdim, mul_zero] at hdim'
      simp [numFlags_eq_one hne hdim', numFlags_eq_one hP hdim, hdim]
    have hfin : FiniteDimensional ℝ (vectorSpan ℝ P) := .of_finrank_pos hdim
    have hfin' : FiniteDimensional ℝ (vectorSpan ℝ (Set.univ.pi fun _ : Fin n ↦ P)) :=
      Module.rank_lt_aleph0_iff.1 ((rank_vectorSpan_univ_pi_const P n).trans_lt
        (Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0 (Module.rank_lt_aleph0 ℝ _)))
    have hprod := numFlags_prod_div_factorial P (Set.univ.pi fun _ : Fin n ↦ P)
    rw [polytopeDim_univ_pi_const, ih, ← pow_succ'] at hprod
    rw [← image_consLinearEquiv_prod_univ_pi,
      numFlags_image (Fin.consLinearEquiv ℝ fun _ ↦ V).injective, Nat.succ_mul, add_comm, hprod]

end Power

/-! ### The bound -/

/-- Bondarenko and Poliakova, proof of Theorem 1, p. 5: inequality (4) for the product of the `n`-th
power of a `d`-polytope `P` with a tetrahedron, whose rank is `r = n * d + 4`. The source takes `n`
divisible by `4`; what is used is that `r = 4 * k`. -/
theorem IsPolytope.four_mul_numFlags_div_factorial_pow_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set V} (hP : IsPolytope P) {n k : ℕ} (hk : n * polytopeDim P + 4 = 4 * k) :
    4 * ((numFlags P : ℝ) / ((polytopeDim P)! : ℝ)) ^ n ≤
      (4 * k : ℝ) * 15 ^ 4 * (numFaces P : ℝ) ^ (4 * n) /
        ((Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
          ((3 * k).choose (2 * k) : ℝ) ^ 2) := by
  have hQ := isPolytope_univ_pi fun _ : Fin n ↦ hP
  have hdimQ := polytopeDim_univ_pi_const P n
  have hT := isPolytope_stdSimplex (ι := Fin 4)
  have hdimT := polytopeDim_stdSimplex (ι := Fin 4)
  have hfacesT := numFaces_stdSimplex (ι := Fin 4)
  have hflagsT := numFlags_stdSimplex (ι := Fin 4)
  simp only [Fintype.card_fin, Nat.reduceSub, Nat.reducePow] at hdimT hfacesT hflagsT
  have hrank : n * polytopeDim P + 3 + 1 = 4 * k := by lia
  have hquartic := quarticBound _ _ k (hQ.prod hT)
    (by rw [hQ.polytopeDim_prod hT, hdimQ, hdimT, hrank])
  have hprod := hQ.numFlags_prod_div_factorial hT
  rw [hdimQ, numFlags_univ_pi_const_div_factorial, hflagsT, hdimT,
    show (4 ! : ℝ) / (3 ! : ℝ) = 4 by norm_num [Nat.factorial], mul_comm _ (4 : ℝ)] at hprod
  rw [numFaces_prod, numFaces_univ_pi_const, hfacesT, ← hrank, Nat.factorial_succ, Nat.cast_mul,
    mul_comm, ← div_div, hprod, hrank] at hquartic
  have hk0 : (0 : ℝ) < (4 * k : ℕ) := by
    rw [← hrank]
    positivity
  refine ((div_le_iff₀' hk0).1 hquartic).trans_eq ?_
  push_cast
  ring

/-- The exponent `1 / (4m)` of the roots below tends to `0`. -/
private theorem tendsto_inv_four_mul :
    Tendsto (fun m : ℕ ↦ ((4 * m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_id.const_mul_atTop' four_pos)

/-- With `D_{4k}` the denominator of inequality (4) and `k = m * d + 1`, the root
`D_{4k} ^ (1 / (4m))` tends to `(6 * √3) ^ d`, since `k / m` tends to `d`. -/
private theorem tendsto_denominator_rpow (d : ℕ) :
    Tendsto (fun m : ℕ ↦ ((Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ m * d + 1) : ℝ) *
      ((3 * (m * d + 1)).choose (2 * (m * d + 1)) : ℝ) ^ 2) ^ (((4 * m : ℕ) : ℝ)⁻¹))
      atTop (𝓝 ((6 * √3) ^ d)) := by
  have hpos (k : ℕ) : (0 : ℝ) < (Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
      ((3 * k).choose (2 * k) : ℝ) ^ 2 := by
    have hmult := Nat.multinomial_pos Finset.univ (fun _ : Fin 4 ↦ k)
    have hchoose := Nat.choose_pos (by lia : 2 * k ≤ 3 * k)
    positivity
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · simpa using tendsto_const_nhds.rpow tendsto_inv_four_mul (Or.inl (hpos 1).ne')
  have hk : Tendsto (fun m : ℕ ↦ m * d + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_id.atTop_mul_const' hd)
  have hexp : Tendsto (fun m : ℕ ↦ (d : ℝ) + 4 * ((4 * m : ℕ) : ℝ)⁻¹) atTop (𝓝 d) := by
    simpa using (tendsto_inv_four_mul.const_mul 4).const_add (d : ℝ)
  have hlim := (Nat.tendsto_multinomial_mul_choose_sq_rpow.comp hk).rpow hexp
    (Or.inl (by positivity))
  rw [Real.rpow_natCast] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := mod_cast hm
  have hk' : (m * d + 1 : ℝ) ≠ 0 := by positivity
  rw [Function.comp_apply, ← Real.rpow_mul (hpos _).le]
  congr 1
  push_cast
  field

/-- Bondarenko and Poliakova, **Theorem 1**, p. 1: `F(P) / d! ≤ N(P) ^ 4 / (6 √3) ^ d` for every
convex `d`-polytope `P`. The statement also says that `P` has finitely many faces, so that the
numbers in it are true counts. -/
theorem flagBound : FlagBound.{u} := by
  intro V _ _ P hP
  refine ⟨hP.finite_setOfPred_isFace, ?_⟩
  set d := polytopeDim P
  have hroot : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (((4 * m : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add 1 4 0 four_ne_zero.symm).comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun m : ℕ ↦ ((d + 1) * 15 ^ 4 : ℝ) ^ (((4 * m : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 1) := by
    simpa using tendsto_const_nhds.rpow tendsto_inv_four_mul
      (Or.inl (by positivity : ((d + 1) * 15 ^ 4 : ℝ) ≠ 0))
  have hlim := ((hroot.mul hconst).mul_const ((numFaces P : ℝ) ^ 4)).div
    (tendsto_denominator_rpow d) (by positivity)
  rw [one_mul, one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := mod_cast hm
  have hpow := hP.four_mul_numFlags_div_factorial_pow_le (n := 4 * m) (k := m * d + 1) (by ring)
  rw [Pi.div_apply, ← Real.pow_rpow_inv_natCast
      (by positivity : 0 ≤ (numFlags P : ℝ) / (d ! : ℝ)) (by lia : 4 * m ≠ 0),
    ← Real.pow_rpow_inv_natCast (by positivity : 0 ≤ (numFaces P : ℝ) ^ 4) (by lia : 4 * m ≠ 0),
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.div_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  refine ((le_div_iff₀' four_pos).2 hpow).trans ?_
  rw [div_right_comm, ← pow_mul]
  gcongr
  have hk : ((m * d + 1 : ℕ) : ℝ) ≤ m * (d + 1) := by
    push_cast
    linarith
  linarith [mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ (15 : ℝ) ^ 4 * (numFaces P : ℝ) ^ (4 * (4 * m)))]

end Convex
