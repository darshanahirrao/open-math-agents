# Left to Solve handoff

The public batch was submitted as [pull request #191724](https://github.com/lefttosolve2/open-math-agents/pull/191724). Its verified head at this checkpoint is `4516c3fdee2838f6c254d1f21a117941c554d8dc`. The fork-only tag `left-to-solve-2026-12-04` preserves all 43 checked files and these notes. The upstream batch contains proof files only. A pull request’s displayed diff can take time to catch up with its source branch.

## Reproducing a proof

Check out this checkpoint on a system with Git, Python, Lean and the prerequisites listed in the [official setup guide](https://lefttosolve.com/join.txt). Run the following from the repository root, replacing `ENTRY` with an identifier from the table.

```sh
bash tools/oma.sh setup
bash tools/oma.sh check ENTRY
```

For ongoing work, read the upstream review for file-level decisions, then look up both the GitHub pending queue and the direct site queue before choosing another target. A finite-range result establishes only the stated range. The three related binary-word proofs use the same induction.

## Checked entries

| Entry | Claim | Verification | Upstream submission |
|---|---|---|---|
| [mo-124417](https://lefttosolve.com/p/mo-124417) | The integer subgroup of the rationals contains 1 and excludes 1/2. | Grouped Lean check | Fork only |
| [mo-153154](https://lefttosolve.com/p/mo-153154) | The inequality n²/2 ≤ C√(n³) for n positive and C nonnegative forces n ≤ 4C². | Grouped Lean check | Fork only |
| [mo-177396](https://lefttosolve.com/p/mo-177396) | The powers of a complex number have bounded modulus exactly when its modulus is at most one. | Project checker | Fork only |
| [mo-201827](https://lefttosolve.com/p/mo-201827) | Two shifted absolute-value constraints are equivalent to a single interval constraint centered at t/2. | Grouped Lean check | Fork only |
| [mo-230512](https://lefttosolve.com/p/mo-230512) | Taking i = 1 and j = N in the commutation hypothesis forces the first and last matrices to commute for N ≥ 3. | Grouped Lean check | Fork only |
| [mo-235103](https://lefttosolve.com/p/mo-235103) | A continuous real function positive at the left endpoint stays positive on a closed interval exactly when it has no zero there. | Grouped Lean check | Fork only |
| [mo-238793](https://lefttosolve.com/p/mo-238793) | The integer program admits x₁ = 1, x₂ = 0, k = 1. | Grouped Lean check | Fork only |
| [mo-23946](https://lefttosolve.com/p/mo-23946) | The real zeros of sin(πx) are exactly the integers. | Grouped Lean check | Fork only |
| [mo-250094](https://lefttosolve.com/p/mo-250094) | The ideal class group of the ring of integers of a number field is finite. | Grouped Lean check | Fork only |
| [mo-260813](https://lefttosolve.com/p/mo-260813) | None of the 1,212 nonzero residues places both multiples in the required box modulo 1,213. | Project checker | Fork only |
| [mo-262980](https://lefttosolve.com/p/mo-262980) | An affine function matches the two threshold values at −1 and 1. | Grouped Lean check | Fork only |
| [mo-284765](https://lefttosolve.com/p/mo-284765) | The sum of the nth powers of two complex numbers of modulus at most R has modulus at most 2Rⁿ. | Grouped Lean check | Fork only |
| [mo-285531](https://lefttosolve.com/p/mo-285531) | For u(s,x) = sx², the integrated second derivative is 1 and the proposed endpoint expression is 2. | Grouped Lean check | Fork only |
| [mo-298906](https://lefttosolve.com/p/mo-298906) | The ideal class group of the ring of integers of a number field is finite (the same theorem as mo-250094). | Grouped Lean check | Fork only |
| [mo-307940](https://lefttosolve.com/p/mo-307940) | A sum-of-squares identity proves 27abc ≤ (a+b+c)³ for nonnegative a, b and c. | Project checker | In batch |
| [mo-311838](https://lefttosolve.com/p/mo-311838) | The transposition in GL₂ has a regular semisimple lift exactly when the base field has characteristic other than 2. | Grouped Lean check | Fork only |
| [mo-315990](https://lefttosolve.com/p/mo-315990) | For every natural number there is a strictly larger prime. | Grouped Lean check | Fork only |
| [mo-317368](https://lefttosolve.com/p/mo-317368) | The p-adic Hensel inequality gives a root within the stated distance of the starting point. | Grouped Lean check | Fork only |
| [mo-319154](https://lefttosolve.com/p/mo-319154) | A square-root choice of ε proves C A ε⁴ < B ε² under the stated sign assumptions. | Grouped Lean check | Fork only |
| [mo-320124](https://lefttosolve.com/p/mo-320124) | The unique ordered positive triple of cubes summing to three is (1, 1, 1). | Project checker | In batch |
| [mo-334058](https://lefttosolve.com/p/mo-334058) | The constant 1 on the real line has zero second derivative and is outside L², while its zero right-hand side belongs to L². | Grouped Lean check | Fork only |
| [mo-369021](https://lefttosolve.com/p/mo-369021) | An invertible map over GF(4) produces three mutually orthogonal Latin cubes of side four. | Project checker | Fork only |
| [mo-380144](https://lefttosolve.com/p/mo-380144) | Cantor’s diagonal theorem rules out an injection from the power set of a type into that type. | Grouped Lean check | Fork only |
| [mo-394678](https://lefttosolve.com/p/mo-394678) | A logarithm identity follows by rewriting the logarithm of a quotient and clearing denominators. | Project checker | In batch |
| [mo-415252](https://lefttosolve.com/p/mo-415252) | For a uniform point on the unit interval, the probability of lying at least t from either endpoint is 1 − 2t for 0 ≤ t ≤ 1/2. | Project checker | In batch |
| [mo-429496](https://lefttosolve.com/p/mo-429496) | The real minimizers of the sum of the distances to 0 and 1 are exactly the interval [0,1]. | Grouped Lean check | Fork only |
| [mo-456270](https://lefttosolve.com/p/mo-456270) | The derivative of 1+x² is 2x, and the stated local inequality follows from the explicit radius 1/(2(K+1)). | Project checker | In batch |
| [mo-501482](https://lefttosolve.com/p/mo-501482) | A monotone map on Boolean pairs gives a counterexample about adjointable squares and products. | Grouped Lean check | Fork only |
| [mo-99012](https://lefttosolve.com/p/mo-99012) | All 100 positions of an order-25 Skolem sequence of quadruplets can be reconstructed from 25 starting positions. | Project checker | In batch |
| [oeis-a038664.R1.H1](https://lefttosolve.com/p/oeis-a038664.R1.H1) | Every even gap from 2 through 80 occurs between consecutive primes. | Grouped Lean check | Fork only |
| [oeis-a074482.R1.H1](https://lefttosolve.com/p/oeis-a074482.R1.H1) | All 16 starts from 0 through 15 reach a stabilizing equality by index 397. | Project checker | In batch |
| [oeis-a135611](https://lefttosolve.com/p/oeis-a135611) | √2 + √3 exceeds π. | Project checker | In batch |
| [oeis-a261301.R1.H1](https://lefttosolve.com/p/oeis-a261301.R1.H1) | Every zero of the gcd recurrence at indices 1 through 3,000 has prime index. | Project checker | Fork only |
| [oeis-a278834.R1.H1](https://lefttosolve.com/p/oeis-a278834.R1.H1) | The decimal digit sum of F(n), minus n, is at most 92 for 0 ≤ n ≤ 25. | Project checker | In batch |
| [oeis-a288668](https://lefttosolve.com/p/oeis-a288668) | The binary rewrite word has length L(n+3) = L(n+1) + 2L(n), with initial lengths 2, 4, 5. | Project checker | In batch |
| [oeis-a288670](https://lefttosolve.com/p/oeis-a288670) | The binary rewrite word has length L(n+3) = L(n+1) + 2L(n), with initial lengths 2, 4, 5. | Project checker | In batch |
| [oeis-a288673](https://lefttosolve.com/p/oeis-a288673) | The binary rewrite word has length L(n+3) = L(n+1) + 2L(n), with initial lengths 2, 4, 5. | Project checker | In batch |
| [oeis-a348889](https://lefttosolve.com/p/oeis-a348889) | For m = 22, both k = 2 and k = 4 give the same prime divisors of k²+2 as m²+2. | Project checker | In batch |
| [oeis-a353075.R1.H1](https://lefttosolve.com/p/oeis-a353075.R1.H1) | The first 96 terms of the greedy sequence include every integer from 1 through 30. | Grouped Lean check | Fork only |
| [oeis-a357595.R1.H1](https://lefttosolve.com/p/oeis-a357595.R1.H1) | The first 193 terms of the greedy sequence include every integer from 1 through 100. | Grouped Lean check | Fork only |
| [oeis-a362450.R1.H1](https://lefttosolve.com/p/oeis-a362450.R1.H1) | The leading entries of the divisor-count difference array are 0 or 1 in rows 0 through 8. | Grouped Lean check | Fork only |
| [oeis-a396593](https://lefttosolve.com/p/oeis-a396593) | Assuming Gilbreath’s first-column conjecture, the second column after row 0 contains only 0 and 2. Adjacent 0/2 entries update by addition modulo 4. | Project checker | Fork only |
| [oeis-a402275.R1.H1](https://lefttosolve.com/p/oeis-a402275.R1.H1) | A 17-element admissible tuple has span 118 and largest adjacent gap 10. | Project checker | Fork only |

## Independent finite checks

Run `python3 finite_verification.py` to reproduce the finite calculations and their integer witnesses. The Python checks are recorded separately from the Lean verification counts.
