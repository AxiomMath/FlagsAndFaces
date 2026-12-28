[![](logo.svg)](https://axiommath.ai/)

# Flags, faces and Kalai's 3^d conjecture

This is a Lean formalization of the results of A. Bondarenko and D. Poliakova, *Flags, faces and Kalai's 3^d conjecture* (version 2).

## Main Results

* Theorem 1: every convex d-polytope P satisfies F(P) / d! ≤ N(P)^4 / (6√3)^d, where N(P) counts nonempty faces and F(P) complete flags.
* Corollary 1: every centrally symmetric convex d-polytope with d ≥ 1 has N(P) ≥ (3√3π)^(d/4) > 2.01^d.
* Proposition A (cutting): if d + 1 = 4k, then F(P) / (4k)! is bounded by N(P)^2 and the mean flag abundances.
* Proposition B (branching): the mean number of outputs of a marking bounds a product of mean flag abundances.
* Proposition C (weighted step): the geometric-mean inequality for weighted vertices of an interval of faces.
* Inequality (4): if d + 1 = 4k, then F(P) / (4k)! ≤ N(P)^4 / D_{4k}.
* The lower bound vol(P) vol(P°) ≥ π^d / d! for centrally symmetric P, which the paper derives from Kuperberg's Corollary 1.6.
* Winter's upper bound vol(P) vol(P°) ≤ 2^d F(P) / (d!)^2 for centrally symmetric P.

See [§Formal Challenge](#formal-challenge) for a formal certificate.

## Dependencies

This depends on [Mathlib](https://github.com/leanprover-community/mathlib4).

## Formal Challenge

A formal challenge file certifying that this repository does formalize the results claimed above is located at [Challenge/Basic.lean](Challenge/Basic.lean), with its definitions in [Challenge/FlagsAndFaces.lean](Challenge/FlagsAndFaces.lean). These files only depend on Mathlib. They contain formal statements of [§Main Results](#main-results) with `sorry` as proof.

This repository can be verified against the formal challenge with the Lean comparator on a Linux machine. First, follow the instructions in https://github.com/leanprover/comparator to install `comparator`. Then, run the following command:
```
lake env comparator Comparator/comparator.json
```

This repository has not yet been verified with the comparator.
