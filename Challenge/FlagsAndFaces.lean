module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Cover

/-!
# Flags and faces of convex polytopes

The target: the results of A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's `3^d`
conjecture*, version 2. For a convex `d`-polytope `P` let `N(P)` be the number of its nonempty
faces and `F(P)` the number of its complete flags. The main statement is Theorem 1 (p. 1),
`F(P) / d! ≤ N(P) ^ 4 / (6 √3) ^ d`. With it stand Corollary 1 (p. 2), Propositions A and B and
inequality (4) (p. 3), Proposition C (p. 4), and the two inequalities for the volume product
that the proof of Corollary 1 quotes (p. 2).

## Main points of the formalization

* A polytope is a set `P` in a real vector space `V` without topology: a nonempty convex hull of
  a finite set. `V` may have infinite dimension; the affine hull of `P` has finite dimension.
* A face is `∅`, `P`, or the set where a linear functional is greatest on `P`. Faces are sets,
  so two functionals with the same set of maximal points give one face.
* `Set.ncard` gives `0` for an infinite set. So `Convex.FlagBound` also asserts that a polytope
  has finitely many faces. Its flags are then finitely many too, and every `ncard`, `∏ᶠ` and
  `∑ᶠ` below is a true count, product or sum.
* `F(P)` is defined by the chains `F_0 ⊂ ... ⊂ F_d = P` of the introduction. Sections 2 and 3 put
  the empty face in front, index by the rank `dim + 1`, and use only the order of the faces by
  inclusion and their rank. So their definitions are made in the namespace `Order` for any
  partial order `α` with a function `rk : α → ℕ`, and are used for the faces of a polytope
  (`Convex.Face P`, with least face `⊥ = ∅` and greatest face `⊤ = P`) and `Convex.faceRank`.
* A complete flag of an interval is a sequence `C : ℕ → α` that is constant from its last element
  on, so that each flag is exactly one sequence and `C i` needs no proof that `i` is in range.
* The vertices of an interval `[A, Y]` of faces are written as the covers of `A` that lie in `Y`.
  In a polytope these are the faces of rank `rk A + 1` between `A` and `Y`.
* "Centrally symmetric" allows any centre in Corollary 1. In the two inequalities for the volume
  product, where the polar is taken about the origin, the centre is the origin.
* Volumes are compared in `ℝ≥0∞`, so that no infinite volume is read as `0`.
-/

@[expose] public section

open scoped Nat

universe u

/-- The geometric mean of `g` over a finite nonempty set `s`: the product of the values, to the
power `1 / |s|`. It is used for positive `g` only. -/
noncomputable def Set.geomMean {α : Type*} (s : Set α) (g : α → ℝ) : ℝ :=
  (∏ᶠ c ∈ s, g c) ^ ((s.ncard : ℝ)⁻¹)

namespace Order

variable {α : Type*} [PartialOrder α] (rk : α → ℕ)

/-- The complete flags `a = C_0 < C_1 < ... < C_m = b` of the interval `[a, b]`, where
`m = rk b - rk a` and each step goes up one rank. The sequence is continued by `C_i = b` for
`i ≥ m`. (Section 2.) -/
def rankFlags (a b : α) : Set (ℕ → α) :=
  {C | C 0 = a ∧
    (∀ i, rk a + i < rk b → C i < C (i + 1) ∧ rk (C (i + 1)) = rk a + i + 1) ∧
    ∀ i, rk b ≤ rk a + i → C i = b}

/-- The flag abundance `u(a, b) = F(a, b) / (rk b - rk a)!` (Section 2), where `F(a, b)` is the
number of the complete flags of `[a, b]`. It is used for `a ≤ b` only. -/
noncomputable def flagAbundance (a b : α) : ℝ :=
  ((rankFlags rk a b).ncard : ℝ) / ((rk b - rk a)! : ℝ)

/-- `Z_J` (Section 3) for the interval `[a, b]`: the sum of the weights `w v` over the vertices
`v` of `[a, b]`, that is, the covers `v ≤ b` of `a`, that do not lie below `J`. -/
noncomputable def weightOutside (a b : α) (w : α → ℝ) (J : α) : ℝ :=
  ∑ᶠ (v : α) (_ : (a ⋖ v ∧ v ≤ b) ∧ ¬ v ≤ J), w v

variable [BoundedOrder α]

/-- `F_{i,j}` (Section 2): the geometric mean of `u(C_i, C_j)` over all complete flags `C` from
`⊥` to `⊤`. It is used for `i ≤ j ≤ rk ⊤` only. -/
noncomputable def meanAbundance (i j : ℕ) : ℝ :=
  (rankFlags rk (⊥ : α) ⊤).geomMean fun C ↦ flagAbundance rk (C i) (C j)

/-- The possible outputs `X_r`, `r = rk ⊤`, of the marking `M` on the flag `C` (Section 2). Start
at `X_0 = ⊥`. At a step `i ∉ M` put `X_i = X_{i-1}`; at a step `i ∈ M` choose a cover `X_i` of
`X_{i-1}` that lies below `C_i` and not below `C_{i-1}`. The step `i` of the paper is `i + 1`
here. -/
def markingOutputs (C : ℕ → α) (M : Finset ℕ) : Set α :=
  {z | ∃ X : ℕ → α, X 0 = ⊥ ∧ X (rk ⊤) = z ∧ ∀ i < rk ⊤,
    (i + 1 ∉ M → X (i + 1) = X i) ∧
    (i + 1 ∈ M → X i ⋖ X (i + 1) ∧ X (i + 1) ≤ C (i + 1) ∧ ¬ X (i + 1) ≤ C i)}

/-- `n(M)` (Section 2): the geometric mean, over all complete flags `C` from `⊥` to `⊤`, of the
number `n(C, M)` of the possible outputs. -/
noncomputable def meanOutputs (M : Finset ℕ) : ℝ :=
  (rankFlags rk (⊥ : α) ⊤).geomMean fun C ↦ ((markingOutputs rk C M).ncard : ℝ)

end Order

namespace Convex

section Definitions

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- `P` is a convex polytope: the convex hull of finitely many points, not empty. -/
def IsPolytope (P : Set V) : Prop :=
  P.Nonempty ∧ ∃ S : Finset V, P = convexHull ℝ (S : Set V)

/-- The dimension of the affine hull of a nonempty set `X`. (For `X = ∅` the value is `0` and is
not used: `Convex.faceRank` treats the empty face apart.) -/
noncomputable def polytopeDim (X : Set V) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ X)

/-- `F` is a face of `P`: the empty set, `P` itself, or the set of the points of `P` at which
some linear functional takes its greatest value on `P`. -/
def IsFace (P F : Set V) : Prop :=
  F = ∅ ∨ F = P ∨ ∃ l : V →ₗ[ℝ] ℝ, F = {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x}

/-- `N(P)`: the number of the nonempty faces of `P`, `P` itself among them. -/
noncomputable def numFaces (P : Set V) : ℕ :=
  {F : Set V | IsFace P F ∧ F.Nonempty}.ncard

/-- The complete flags of `P`: the chains `F_0 ⊂ F_1 ⊂ ... ⊂ F_d = P` of nonempty faces of `P`,
where `d = dim P` and `F_i` has dimension `i`. -/
def completeFlags (P : Set V) : Set (Fin (polytopeDim P + 1) → Set V) :=
  {F | (∀ i, IsFace P (F i) ∧ (F i).Nonempty ∧ polytopeDim (F i) = (i : ℕ)) ∧
    StrictMono F ∧ F (Fin.last (polytopeDim P)) = P}

/-- `F(P)`: the number of the complete flags of `P`. -/
noncomputable def numFlags (P : Set V) : ℕ :=
  (completeFlags P).ncard

/-- The faces of `P`, the empty face among them, ordered by inclusion. -/
abbrev Face (P : Set V) : Type u :=
  {F : Set V // IsFace P F}

/-- The least face of `P` is `∅`, and the greatest is `P`. -/
instance (P : Set V) : BoundedOrder (Face P) where
  top := ⟨P, Or.inr (Or.inl rfl)⟩
  le_top F := F.2.elim (fun h ↦ h.trans_subset (Set.empty_subset P)) fun h ↦
    h.elim (fun h ↦ h.subset) fun ⟨_, h⟩ ↦ h.trans_subset (Set.sep_subset _ _)
  bot := ⟨∅, Or.inl rfl⟩
  bot_le F := Set.empty_subset F.1

open Classical in
/-- The rank of a face (Section 2): `rk X = dim X + 1`, and `rk ∅ = 0`. -/
noncomputable def faceRank {P : Set V} (F : Face P) : ℕ :=
  if F.1 = ∅ then 0 else polytopeDim F.1 + 1

/-- The polar of a set `P` in a Euclidean space: the points `y` with `⟪x, y⟫ ≤ 1` for every `x`
of `P`. -/
def polarSet {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ x ∈ P, inner ℝ x y ≤ 1}

end Definitions

/-- **Theorem 1** (p. 1). For every convex `d`-polytope `P`,
`F(P) / d! ≤ N(P) ^ 4 / (6 √3) ^ d`. The first clause, that `P` has finitely many faces, is not
in the wording of the source: it says that `N(P)` and `F(P)` are true counts. -/
def FlagBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (P : Set V), IsPolytope P →
    {F : Set V | IsFace P F}.Finite ∧
    (numFlags P : ℝ) / ((polytopeDim P)! : ℝ) ≤
      (numFaces P : ℝ) ^ 4 / (6 * √3) ^ polytopeDim P

/-- **Corollary 1** (p. 2). Every centrally symmetric convex `d`-polytope `P` with `d ≥ 1`
satisfies `N(P) ≥ (3 √3 π) ^ (d / 4) > 2.01 ^ d`. The centre `c` may be any point. -/
def SymmetricFaceBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (P : Set V), IsPolytope P →
    1 ≤ polytopeDim P → (∃ c : V, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) →
    (3 * √3 * Real.pi) ^ ((polytopeDim P : ℝ) / 4) ≤ (numFaces P : ℝ) ∧
    (2.01 : ℝ) ^ polytopeDim P < (3 * √3 * Real.pi) ^ ((polytopeDim P : ℝ) / 4)

/-- **Proposition A** (Cutting, p. 3). If `r = d + 1 = 4k`, then `F(P) / (4k)!` is at most
`N(P) ^ 2 / (4k; k, k, k, k)` times `F_{0,k} F_{k,2k} F_{2k,3k} F_{3k,4k}`. -/
def CuttingBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (P : Set V) (k : ℕ), IsPolytope P →
    polytopeDim P + 1 = 4 * k →
    (numFlags P : ℝ) / ((4 * k)! : ℝ) ≤
      (numFaces P : ℝ) ^ 2 / (Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
        (Order.meanAbundance (faceRank (P := P)) 0 k *
          Order.meanAbundance (faceRank (P := P)) k (2 * k) *
          Order.meanAbundance (faceRank (P := P)) (2 * k) (3 * k) *
          Order.meanAbundance (faceRank (P := P)) (3 * k) (4 * k))

/-- **Proposition B** (Branching, p. 3). If `r = d + 1 = 4k` and `M` consists of any `2k` of the
last `3k` steps `k + 1, ..., 4k`, then `n(M) ≥ F_{0,k} F_{k,2k}`. -/
def BranchingBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (P : Set V) (k : ℕ) (M : Finset ℕ),
    IsPolytope P → polytopeDim P + 1 = 4 * k →
    M ⊆ Finset.Icc (k + 1) (4 * k) → M.card = 2 * k →
    Order.meanAbundance (faceRank (P := P)) 0 k *
        Order.meanAbundance (faceRank (P := P)) k (2 * k) ≤
      Order.meanOutputs (faceRank (P := P)) M

/-- **Proposition C** (Weighted step, p. 4). Let `[A, Y]` be an interval of faces of a polytope
`P`, of rank `m ≥ 2`, with a weight `w v > 0` on each of its vertices, and let `1 ≤ s ≤ m`. Over
the complete flags `D` of `[A, Y]`, with `V = D_1`, `B = D_{m-1}` and `H = D_s`, the geometric
mean of `Z_B` is at least that of `w_V u(A, H) / u(V, H)`. -/
def WeightedStepBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (P : Set V) (A Y : Face P) (w : Face P → ℝ)
    (m s : ℕ), IsPolytope P → A ≤ Y → faceRank Y = faceRank A + m → 2 ≤ m →
    (∀ v, A ⋖ v → v ≤ Y → 0 < w v) → 1 ≤ s → s ≤ m →
    ((Order.rankFlags faceRank A Y).geomMean fun D ↦ w (D 1) *
      (Order.flagAbundance faceRank A (D s) / Order.flagAbundance faceRank (D 1) (D s))) ≤
    (Order.rankFlags faceRank A Y).geomMean fun D ↦ Order.weightOutside A Y w (D (m - 1))

/-- **Inequality (4)** (p. 3). If `r = d + 1 = 4k`, then `F(P) / (4k)! ≤ N(P) ^ 4 / D_{4k}`, where
`D_{4k}` is `(4k; k, k, k, k)` times the square of `3k choose 2k`. -/
def QuarticBound : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (P : Set V) (k : ℕ), IsPolytope P →
    polytopeDim P + 1 = 4 * k →
    (numFlags P : ℝ) / ((4 * k)! : ℝ) ≤
      (numFaces P : ℝ) ^ 4 /
        ((Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ k) : ℝ) *
          ((3 * k).choose (2 * k) : ℝ) ^ 2)

/-- **The lower bound for the volume product** (p. 2, derived there from G. Kuperberg, *From the
Mahler conjecture to Gauss linking integrals*, Corollary 1.6). For a convex polytope `P = -P` of
full dimension `d ≥ 1` in Euclidean space, `vol(P) vol(P°) ≥ π ^ d / d!`. -/
def VolumeProductLowerBound : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), 1 ≤ d → IsPolytope P → polytopeDim P = d →
    (∀ x ∈ P, -x ∈ P) →
    ENNReal.ofReal (Real.pi ^ d / (d ! : ℝ)) ≤
      MeasureTheory.volume P * MeasureTheory.volume (polarSet P)

/-- **The upper bound for the volume product by flags** (p. 2, quoted there from M. Winter, *A
relation between Mahler volume and flag number for convex polytopes*, Corollary 2). For a convex
polytope `P = -P` of full dimension `d ≥ 1` in Euclidean space,
`vol(P) vol(P°) ≤ 2 ^ d F(P) / (d!) ^ 2`. -/
def VolumeProductUpperBound : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), 1 ≤ d → IsPolytope P → polytopeDim P = d →
    (∀ x ∈ P, -x ∈ P) →
    MeasureTheory.volume P * MeasureTheory.volume (polarSet P) ≤
      ENNReal.ofReal (2 ^ d * (numFlags P : ℝ) / (d ! : ℝ) ^ 2)

end Convex

/-- **The target.** All the numbered theorems of the approved target file, in its order: Theorem 1
and Corollary 1 of the paper, its Propositions A, B and C, its inequality (4), and the two
inequalities for the volume product that it quotes. No hypothesis is added to any of them. -/
def FlagsAndFaces : Prop :=
  Convex.FlagBound.{u} ∧ Convex.SymmetricFaceBound.{u} ∧ Convex.CuttingBound.{u} ∧
    Convex.BranchingBound.{u} ∧ Convex.WeightedStepBound.{u} ∧ Convex.QuarticBound.{u} ∧
    Convex.VolumeProductLowerBound ∧ Convex.VolumeProductUpperBound
