module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
import FlagsFaces.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Cast

/-!
# Exponential growth of a product of multinomial coefficients

The number `D_{4k} = (4k; k, k, k, k) * (3k choose 2k) ^ 2` is the denominator of the quartic bound
for the number of complete flags of a polytope. This file states its rate of growth.

## Main statements

* `Nat.tendsto_multinomial_mul_choose_sq_rpow`: `D_{4k} ^ (1 / (4k))` tends to `6 * √3`.

## References

* A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d` conjecture*, version 2
-/

public section

open Filter Topology
open scoped Nat

/-- The number `D_{4k} = (4k; k, k, k, k) * (3k choose 2k) ^ 2` as a quotient of factorials, each
written as `(c * k)!`, the form in which Stirling's formula is applied to it. -/
private theorem multinomial_mul_choose_sq_eq (k : ℕ) :
    (Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) * ((3 * k).choose (2 * k) : ℝ) ^ 2 =
      (4 * k)! * (3 * k)! ^ 2 / ((1 * k)! ^ 6 * (2 * k)! ^ 2) := by
  have hmult : (k ! : ℝ) ^ 4 * Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) = (4 * k)! :=
    mod_cast by simpa using Nat.multinomial_spec Finset.univ fun _ : Fin 4 ↦ k
  rw [Nat.cast_choose ℝ (by lia : 2 * k ≤ 3 * k), show 3 * k - 2 * k = k by lia, one_mul, ← hmult]
  field

/-- (Bondarenko and Poliakova, proof of Theorem 1, p. 5): for
`D_{4k} = (4k; k, k, k, k) * (3k choose 2k) ^ 2`, the root `D_{4k} ^ (1 / (4k))` tends to `6 * √3`
as `k` tends to infinity. -/
theorem Nat.tendsto_multinomial_mul_choose_sq_rpow :
    Tendsto (fun k : ℕ ↦ ((Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
      ((3 * k).choose (2 * k) : ℝ) ^ 2) ^ (1 / (4 * k : ℝ))) atTop (𝓝 (6 * √3)) := by
  have hlim := ((((Stirling.tendsto_log_factorial_mul_div_sub_mul_log 4).add
    ((Stirling.tendsto_log_factorial_mul_div_sub_mul_log 3).const_mul 2)).sub
    ((Stirling.tendsto_log_factorial_mul_div_sub_mul_log 1).const_mul 6)).sub
    ((Stirling.tendsto_log_factorial_mul_div_sub_mul_log 2).const_mul 2)).div_const 4
  have hval : Real.exp (((((4 : ℕ) * Real.log (4 : ℕ) - (4 : ℕ)) +
      2 * ((3 : ℕ) * Real.log (3 : ℕ) - (3 : ℕ))) - 6 * ((1 : ℕ) * Real.log (1 : ℕ) - (1 : ℕ)) -
      2 * ((2 : ℕ) * Real.log (2 : ℕ) - (2 : ℕ))) / 4) = 6 * √3 := by
    rw [← Real.exp_log (by positivity : 0 < 6 * √3), Real.log_mul (by simp) (by simp),
      Real.log_sqrt (by simp), show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by simp) (by simp)]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_one]
    congr 1
    push_cast
    ring
  rw [← hval]
  refine ((Real.continuous_exp.tendsto _).comp hlim).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := mod_cast hk
  rw [multinomial_mul_choose_sq_eq, Real.rpow_def_of_pos (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Function.comp_apply]
  congr 1
  push_cast
  field
