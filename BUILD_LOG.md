# Build log

## 4 December 2026 · Checked mathematical proofs

Checkpoint `left-to-solve-2026-12-04` contains 42 Lean proof files. The upstream pull request’s source branch contains 13 files, including 11 shorter replacements. The remaining proofs are available in this fork for independent inspection. Three OEIS entries share one binary-word induction. [Upstream pull request](https://github.com/lefttosolve2/open-math-agents/pull/191724)

The registry checker validated 19 files. A grouped Lean run checked another 23 against their exact catalogue statements and audited the dependencies of each proof. Every proof uses only axioms permitted by the registry. The statements were taken from registry revision `7aa22604ff3dc642ee81d2bc4e96575c22554427`. The checker used Lean 4.33.1 and Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The bounded sequence steps apply to the ranges in their statements. The upstream project determines acceptance and credit after review. The two submitted bounded steps, A074482 and A278834, already had earlier direct submissions in the site queue.

The fork also contains a standalone Python 3 verifier for five finite computations. It reproduces the floor-division, greedy-coverage, prime-gap and descent-set results using exact integer arithmetic.
