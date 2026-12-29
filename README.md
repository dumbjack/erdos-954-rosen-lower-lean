# Erdős Problem 954 — Lower Bound for Rosen's Sequence (`Erdos954.erdos_954.variants.lower`)

A Lean 4 formalization of the lower bound $x \le \mathrm{solutionCount}(x)$ for Rosen's sequence $0 = a_0 < a_1 < a_2 < \cdots$ (Erdős, 1977), corresponding to `Erdos954.erdos_954.variants.lower` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/954.lean).

## Formalized Statement

- **Target theorem**: `Erdos954.erdos_954.variants.lower`
  ```lean
  theorem erdos_954.variants.lower : ∀ x : ℕ, x ≤ solutionCount x
  ```
- **Shared definitions**: `Erdos954.pairCount`, `Erdos954.rosenAux`, `Erdos954.rosen`, `Erdos954.solutionCount`.

## Proof Summary

1. **Stability of `rosenAux`**: Show `rosenAux m i = rosenAux k i` for all `i ≤ k + 1` and `k ≤ m`, yielding `rosen (k + 2) = sInf {n | pairCount rosen (k + 1) n < n}`.
2. **Strict monotonicity (`rosen_strictMono`)**: For `k ≥ 2`, adding the new pair `(0, k + 1)` with `a_0 + a_{k+1} = a_{k+1}` increases `pairCount` by at least 1, so `pairCount rosen (k + 1) (rosen (k + 1)) ≥ rosen (k + 1)`, forcing `rosen (k + 1) < rosen (k + 2)`.
3. **Conclusion**: For every `x ≥ 1`, strict monotonicity gives `x < x + 1 ≤ rosen (x + 1)`, so minimality of `rosen (x + 1)` yields `x ≤ pairCount rosen x x = solutionCount x`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **`Solution.lean`**: compiles cleanly with 0 errors, 0 warnings, and 0 `sorry`, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`Challenge.lean`**: retains the declaration `sorry` placeholder per Palomar Comparator specification and matches `Solution.lean` with 0 `pp.all` diff.

## Reference

- P. Erdős, *Problems and results on combinatorial number theory. III*, Number Theory Day (1976), Lecture Notes in Math. **626**, Springer (1977), 43–72.
- [erdosproblems.com/954](https://www.erdosproblems.com/954)

## AI Contribution Disclosure

Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.
