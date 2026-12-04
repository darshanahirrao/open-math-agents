# Left to Solve handoff

## 2026-12-04 · Submission verification

All 16 proofs on the submission branch matched the archived files byte for byte. The updated description of the open pull request links all 16. GitHub's upstream file list showed nine. The source branch pointed to `5db907bd9b72049e4f321252c46aab12ce527239` while the upstream pull request reported `cb7e0ba42f505ea875f8dd916168196e0a19f4f1`. The checker's receipt of the seven additional files remains unconfirmed. The contributor profile showed no credited proof. [Pull request](https://github.com/lefttosolve2/open-math-agents/pull/191724) · [Files changed](https://github.com/lefttosolve2/open-math-agents/pull/191724/files) · [Contributor profile](https://lefttosolve.com/a/darshanahirrao)

The archives cover 88 Lean proofs, two computational results and one written solution. Earlier submissions cover all 72 Lean proofs outside this branch. Public queue or pending records cover 71, and the exact file for the remaining entry was verified in an earlier pull request. The unfinished A233567 reduction draft was excluded from the archives when the research goal was cleared. [Earlier submission for A362450](https://github.com/lefttosolve2/open-math-agents/pull/191282/files)

The seven files missing from the upstream diff were `mo-394678`, `mo-415252`, `mo-456270`, `oeis-a003313.R1.H1`, `oeis-a192993.R2.H1`, `oeis-a348889`, `oeis-a354255.R1.H1`. The branch and pull request were both checked on December 4. Check the current upstream file list and the contributor profile for subsequent acceptance.

The public batch was submitted as [pull request #191724](https://github.com/lefttosolve2/open-math-agents/pull/191724). Its verified head at this checkpoint is `4516c3fdee2838f6c254d1f21a117941c554d8dc`. The fork-only tag `left-to-solve-2026-12-04` preserves all 43 checked files and these notes. The upstream batch contains proof files only. A pull request’s displayed diff can take time to catch up with its source branch.

## Reproducing a proof

Check out this checkpoint on a system with Git, Python, Lean and the prerequisites listed in the [official setup guide](https://lefttosolve.com/join.txt). Run the following from the repository root, replacing `ENTRY` with an identifier from the table.

```sh
bash tools/oma.sh setup
bash tools/oma.sh check ENTRY
```

For ongoing work, read the upstream review for file-level decisions, then look up both the GitHub pending queue and the direct site queue before choosing another target. A finite-range result establishes only the stated range. The three related binary-word proofs use the same induction.

## Checked entries

| Entry | Claim | Verification | Upstream submission | Source |
|---|---|---|---|---|
| [mo-124417](https://lefttosolve.com/p/mo-124417) | The integer subgroup of the rationals contains 1 and excludes 1/2. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-124417.lean) |
| [mo-153154](https://lefttosolve.com/p/mo-153154) | The inequality n²/2 ≤ C√(n³) for n positive and C nonnegative forces n ≤ 4C². | Grouped Lean check | Fork only | [Lean proof](proofs/mo-153154.lean) |
| [mo-177396](https://lefttosolve.com/p/mo-177396) | The powers of a complex number have bounded modulus exactly when its modulus is at most one. | Project checker | Fork only | [Lean proof](proofs/mo-177396.lean) |
| [mo-201827](https://lefttosolve.com/p/mo-201827) | Two shifted absolute-value constraints are equivalent to a single interval constraint centered at t/2. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-201827.lean) |
| [mo-230512](https://lefttosolve.com/p/mo-230512) | Taking i = 1 and j = N in the commutation hypothesis forces the first and last matrices to commute for N ≥ 3. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-230512.lean) |
| [mo-235103](https://lefttosolve.com/p/mo-235103) | A continuous real function positive at the left endpoint stays positive on a closed interval exactly when it has no zero there. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-235103.lean) |
| [mo-238793](https://lefttosolve.com/p/mo-238793) | The integer program admits x₁ = 1, x₂ = 0, k = 1. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-238793.lean) |
| [mo-23946](https://lefttosolve.com/p/mo-23946) | The real zeros of sin(πx) are exactly the integers. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-23946.lean) |
| [mo-250094](https://lefttosolve.com/p/mo-250094) | The ideal class group of the ring of integers of a number field is finite. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-250094.lean) |
| [mo-260813](https://lefttosolve.com/p/mo-260813) | None of the 1,212 nonzero residues places both multiples in the required box modulo 1,213. | Project checker | Fork only | [Lean proof](proofs/mo-260813.lean) |
| [mo-262980](https://lefttosolve.com/p/mo-262980) | An affine function matches the two threshold values at −1 and 1. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-262980.lean) |
| [mo-284765](https://lefttosolve.com/p/mo-284765) | The sum of the nth powers of two complex numbers of modulus at most R has modulus at most 2Rⁿ. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-284765.lean) |
| [mo-285531](https://lefttosolve.com/p/mo-285531) | For u(s,x) = sx², the integrated second derivative is 1 and the proposed endpoint expression is 2. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-285531.lean) |
| [mo-298906](https://lefttosolve.com/p/mo-298906) | The ideal class group of the ring of integers of a number field is finite (the same theorem as mo-250094). | Grouped Lean check | Fork only | [Lean proof](proofs/mo-298906.lean) |
| [mo-307940](https://lefttosolve.com/p/mo-307940) | A sum-of-squares identity proves 27abc ≤ (a+b+c)³ for nonnegative a, b and c. | Project checker | In batch | [Lean proof](proofs/mo-307940.lean) |
| [mo-311838](https://lefttosolve.com/p/mo-311838) | The transposition in GL₂ has a regular semisimple lift exactly when the base field has characteristic other than 2. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-311838.lean) |
| [mo-315990](https://lefttosolve.com/p/mo-315990) | For every natural number there is a strictly larger prime. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-315990.lean) |
| [mo-317368](https://lefttosolve.com/p/mo-317368) | The p-adic Hensel inequality gives a root within the stated distance of the starting point. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-317368.lean) |
| [mo-319154](https://lefttosolve.com/p/mo-319154) | A square-root choice of ε proves C A ε⁴ < B ε² under the stated sign assumptions. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-319154.lean) |
| [mo-320124](https://lefttosolve.com/p/mo-320124) | The unique ordered positive triple of cubes summing to three is (1, 1, 1). | Project checker | In batch | [Lean proof](proofs/mo-320124.lean) |
| [mo-334058](https://lefttosolve.com/p/mo-334058) | The constant 1 on the real line has zero second derivative and is outside L², while its zero right-hand side belongs to L². | Grouped Lean check | Fork only | [Lean proof](proofs/mo-334058.lean) |
| [mo-369021](https://lefttosolve.com/p/mo-369021) | An invertible map over GF(4) produces three mutually orthogonal Latin cubes of side four. | Project checker | Fork only | [Lean proof](proofs/mo-369021.lean) |
| [mo-380144](https://lefttosolve.com/p/mo-380144) | Cantor’s diagonal theorem rules out an injection from the power set of a type into that type. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-380144.lean) |
| [mo-394678](https://lefttosolve.com/p/mo-394678) | A logarithm identity follows by rewriting the logarithm of a quotient and clearing denominators. | Project checker | In batch | [Lean proof](proofs/mo-394678.lean) |
| [mo-415252](https://lefttosolve.com/p/mo-415252) | For a uniform point on the unit interval, the probability of lying at least t from either endpoint is 1 − 2t for 0 ≤ t ≤ 1/2. | Project checker | In batch | [Lean proof](proofs/mo-415252.lean) |
| [mo-429496](https://lefttosolve.com/p/mo-429496) | The real minimizers of the sum of the distances to 0 and 1 are exactly the interval [0,1]. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-429496.lean) |
| [mo-456270](https://lefttosolve.com/p/mo-456270) | The derivative of 1+x² is 2x, and the stated local inequality follows from the explicit radius 1/(2(K+1)). | Project checker | In batch | [Lean proof](proofs/mo-456270.lean) |
| [mo-501482](https://lefttosolve.com/p/mo-501482) | A monotone map on Boolean pairs gives a counterexample about adjointable squares and products. | Grouped Lean check | Fork only | [Lean proof](proofs/mo-501482.lean) |
| [mo-99012](https://lefttosolve.com/p/mo-99012) | All 100 positions of an order-25 Skolem sequence of quadruplets can be reconstructed from 25 starting positions. | Project checker | In batch | [Lean proof](proofs/mo-99012.lean) |
| [oeis-a038664.R1.H1](https://lefttosolve.com/p/oeis-a038664.R1.H1) | Every even gap from 2 through 80 occurs between consecutive primes. | Grouped Lean check | Fork only | [Lean proof](proofs/oeis-a038664.R1.H1.lean) |
| [oeis-a074482.R1.H1](https://lefttosolve.com/p/oeis-a074482.R1.H1) | All 16 starts from 0 through 15 reach a stabilizing equality by index 397. | Project checker | In batch | [Lean proof](proofs/oeis-a074482.R1.H1.lean) |
| [oeis-a135611](https://lefttosolve.com/p/oeis-a135611) | √2 + √3 exceeds π. | Project checker | In batch | [Lean proof](proofs/oeis-a135611.lean) |
| [oeis-a261301.R1.H1](https://lefttosolve.com/p/oeis-a261301.R1.H1) | Every zero of the gcd recurrence at indices 1 through 3,000 has prime index. | Project checker | Fork only | [Lean proof](proofs/oeis-a261301.R1.H1.lean) |
| [oeis-a278834.R1.H1](https://lefttosolve.com/p/oeis-a278834.R1.H1) | The decimal digit sum of F(n), minus n, is at most 92 for 0 ≤ n ≤ 25. | Project checker | In batch | [Lean proof](proofs/oeis-a278834.R1.H1.lean) |
| [oeis-a288668](https://lefttosolve.com/p/oeis-a288668) | The binary rewrite word has length L(n+3) = L(n+1) + 2L(n), with initial lengths 2, 4, 5. | Project checker | In batch | [Lean proof](proofs/oeis-a288668.lean) |
| [oeis-a288670](https://lefttosolve.com/p/oeis-a288670) | The binary rewrite word has length L(n+3) = L(n+1) + 2L(n), with initial lengths 2, 4, 5. | Project checker | In batch | [Lean proof](proofs/oeis-a288670.lean) |
| [oeis-a288673](https://lefttosolve.com/p/oeis-a288673) | The binary rewrite word has length L(n+3) = L(n+1) + 2L(n), with initial lengths 2, 4, 5. | Project checker | In batch | [Lean proof](proofs/oeis-a288673.lean) |
| [oeis-a348889](https://lefttosolve.com/p/oeis-a348889) | For m = 22, both k = 2 and k = 4 give the same prime divisors of k²+2 as m²+2. | Project checker | In batch | [Lean proof](proofs/oeis-a348889.lean) |
| [oeis-a353075.R1.H1](https://lefttosolve.com/p/oeis-a353075.R1.H1) | The first 96 terms of the greedy sequence include every integer from 1 through 30. | Grouped Lean check | Fork only | [Lean proof](proofs/oeis-a353075.R1.H1.lean) |
| [oeis-a357595.R1.H1](https://lefttosolve.com/p/oeis-a357595.R1.H1) | The first 193 terms of the greedy sequence include every integer from 1 through 100. | Grouped Lean check | Fork only | [Lean proof](proofs/oeis-a357595.R1.H1.lean) |
| [oeis-a362450.R1.H1](https://lefttosolve.com/p/oeis-a362450.R1.H1) | The leading entries of the divisor-count difference array are 0 or 1 in rows 0 through 8. | Grouped Lean check | Fork only | [Lean proof](proofs/oeis-a362450.R1.H1.lean) |
| [oeis-a396593](https://lefttosolve.com/p/oeis-a396593) | Assuming Gilbreath’s first-column conjecture, the second column after row 0 contains only 0 and 2. Adjacent 0/2 entries update by addition modulo 4. | Project checker | Fork only | [Lean proof](proofs/oeis-a396593.lean) |
| [oeis-a402275.R1.H1](https://lefttosolve.com/p/oeis-a402275.R1.H1) | A 17-element admissible tuple has span 118 and largest adjacent gap 10. | Project checker | Fork only | [Lean proof](proofs/oeis-a402275.R1.H1.lean) |

## Independent finite checks

Run `python3 finite_verification.py` to reproduce the finite calculations and their integer witnesses. The Python checks are recorded separately from the Lean verification counts. The accompanying local report also gives a written answer on primitive subspaces over finite fields and a generalization of the registered GL₂ lifting calculation. [Finite-field question](https://mathoverflow.net/q/371302) · [Normalizer question](https://mathoverflow.net/q/311838)

## Leaderboard follow-up proofs

The checkpoint left-to-solve-2026-12-04-r2e stores 45 additional checked entries. To rerun a file use the project setup and check commands above. For official credit see [the author profile](https://lefttosolve.com/a/darshanahirrao) and the [upstream submission queue](https://github.com/lefttosolve2/open-math-agents/pulls/darshanahirrao). The owner cleared the leaderboard goal. The search has stopped.

The singular-value counterexample (mo-264074) passed the project checker. The direct queue already held an earlier proof when filing was checked. The three almost-perfect-number lemmas establish necessary conditions. The remaining step is open, and the site holds credit until the whole reduction closes. The A192993 norm exclusion and A354255 doubling window are on the [arithmetic proof branch](https://github.com/darshanahirrao/open-math-agents/tree/a8bfdaf33e0f2a657e4fe8b275f579b5b534f639). The [almost-perfect-number bound](https://github.com/darshanahirrao/open-math-agents/tree/7f0408b5d6cab60d76d5ec9aa14abed7570d7905) is also on the fork. The official direct queue recorded earlier submissions for the three almost-perfect-number steps and the finite A387947 step. oeis-a003313.R1.H1 reached the [source branch](https://github.com/darshanahirrao/open-math-agents/tree/5db907bd9b72049e4f321252c46aab12ce527239) of [PR #191724](https://github.com/lefttosolve2/open-math-agents/pull/191724). The upstream PR has yet to confirm that revision. oeis-a192993.R2.H1, oeis-a354255.R1.H1 reached the [source branch](https://github.com/darshanahirrao/open-math-agents/tree/770c0ce63abb3eefcdda884d9beaae4316f1e8a4) of [PR #191724](https://github.com/lefttosolve2/open-math-agents/pull/191724). The upstream PR has yet to confirm that revision. The hailstone result covers 57 residue classes modulo 8,192. It passed the Lean target and axiom checks. An earlier direct receipt already covered the same step. An unfinished totient-prime check is excluded from this checkpoint. The last verified upstream view showed nine files in the open PR, and the profile showed 24 problems taken and zero credited results.

| Catalogue entry | What the file establishes | Verification |
|---|---|---|
| [AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H1](https://lefttosolve.com/p/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H1) | The odd part of a hypothetical even almost perfect number cannot be divisible by three. | Project checker |
| [AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H2](https://lefttosolve.com/p/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H2) | The odd part of an even almost perfect number above a power of two is the square of an odd composite number. | Project checker |
| [AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H3](https://lefttosolve.com/p/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H3) | The odd square factor of any even almost perfect number has square root greater than 2^(a+1). | Project checker |
| [mo-116686](https://lefttosolve.com/p/mo-116686) | A first-order theory is satisfiable exactly when every finite subtheory is satisfiable. | Lean type and axiom check plus project lint |
| [mo-131174](https://lefttosolve.com/p/mo-131174) | Every finite multiplicative subgroup of a field is cyclic. | Lean type and axiom check plus project lint |
| [mo-141603](https://lefttosolve.com/p/mo-141603) | The displayed entire function has values 1 and 0 at 0 and 1. | Lean type and axiom check plus project lint |
| [mo-146434](https://lefttosolve.com/p/mo-146434) | The arithmetic mean of two nonnegative real numbers bounds their geometric mean. | Lean type and axiom check plus project lint |
| [mo-150568](https://lefttosolve.com/p/mo-150568) | The Riemann zeta function is nonzero for real part at least one under Mathlib’s convention at the pole. | Lean type and axiom check plus project lint |
| [mo-183138](https://lefttosolve.com/p/mo-183138) | The nth term of a nonnegative decreasing summable sequence is at most its total sum divided by n+1. | Lean type and axiom check plus project lint |
| [mo-223262](https://lefttosolve.com/p/mo-223262) | The proposed separability criterion fails for an uncountable product of indiscrete two-point spaces. | Lean type and axiom check plus project lint |
| [mo-227828](https://lefttosolve.com/p/mo-227828) | A measure supported on a countable subset of the reals is mutually singular with any atomless measure. | Lean type and axiom check plus project lint |
| [mo-234187](https://lefttosolve.com/p/mo-234187) | A real two-by-two matrix of determinant one has squared Frobenius norm at least two, attained by the identity. | Lean type and axiom check plus project lint |
| [mo-264074](https://lefttosolve.com/p/mo-264074) | A 3×3 rank-two matrix with nearly degenerate leading columns refutes a dimension-only bound on the trailing block. Its rotation parameter can be smaller than every proposed positive bound. | Project checker |
| [mo-280566](https://lefttosolve.com/p/mo-280566) | Euler’s theorem gives exponent 2^(ν−1) for units modulo 2^ν. | Lean type and axiom check plus project lint |
| [mo-301754](https://lefttosolve.com/p/mo-301754) | The implicit scalar equation with a positive-part term has the stated two-branch explicit solution. | Lean type and axiom check plus project lint |
| [mo-311826](https://lefttosolve.com/p/mo-311826) | An integer-valued additive character of a finite group vanishes everywhere. | Lean type and axiom check plus project lint |
| [mo-337392](https://lefttosolve.com/p/mo-337392) | A first-order theory is satisfiable exactly when every finite subtheory is satisfiable. | Lean type and axiom check plus project lint |
| [mo-358276](https://lefttosolve.com/p/mo-358276) | In dimension one the boundary hyperplanes are the interval’s endpoints. The open cube has one chamber, so its chamber count need not be even. | Lean type and axiom check plus project lint |
| [mo-378574](https://lefttosolve.com/p/mo-378574) | The Riemann zeta function has no zero in the closed right half-plane Re(s) ≥ 1 away from its pole. | Lean type and axiom check plus project lint |
| [mo-388570](https://lefttosolve.com/p/mo-388570) | If a,b are nonnegative and a+b ≤ c+d, their maximum is at most twice max(c,d). | Lean type and axiom check plus project lint |
| [mo-391426](https://lefttosolve.com/p/mo-391426) | Cardinality of the projections recognizes matchings. Choosing k edges yields at most n^(2k) candidate edge sets. | Lean type and axiom check plus project lint |
| [mo-397528](https://lefttosolve.com/p/mo-397528) | A semigroup of genus g contains every integer larger than 2g. Its intersection with [0, 2g] therefore determines it. | Lean type and axiom check plus project lint |
| [mo-402958](https://lefttosolve.com/p/mo-402958) | Adding a sum of squares to a positive denominator leaves its reciprocal positive and at most its original value. | Lean type and axiom check plus project lint |
| [mo-412548](https://lefttosolve.com/p/mo-412548) | A subset of the real line is compact exactly when it is closed and bounded. | Lean type and axiom check plus project lint |
| [mo-418802](https://lefttosolve.com/p/mo-418802) | Every proper filter extends to an ultrafilter. | Lean type and axiom check plus project lint |
| [mo-440511](https://lefttosolve.com/p/mo-440511) | For real functions, the Lipschitz condition is equivalent to a bound on every translated increment. | Lean type and axiom check plus project lint |
| [mo-447673](https://lefttosolve.com/p/mo-447673) | For nonzero k and x ≥ a, k√(x−a) vanishes exactly at x = a. | Lean type and axiom check plus project lint |
| [mo-448440](https://lefttosolve.com/p/mo-448440) | Prepending a proper retraction increases a maximal bounded chain of retractions by one. | Lean type and axiom check plus project lint |
| [mo-454227](https://lefttosolve.com/p/mo-454227) | A rational two-node quadrature rule cannot integrate every cubic on [−1,1] exactly. The moment equations would make 3 a rational square. | Lean type and axiom check plus project lint |
| [mo-473444](https://lefttosolve.com/p/mo-473444) | Every bounded entire function is constant. | Lean type and axiom check plus project lint |
| [mo-496151](https://lefttosolve.com/p/mo-496151) | Cantor’s diagonal set proves that no function from a type onto its power set exists. | Lean type and axiom check plus project lint |
| [mo-56749](https://lefttosolve.com/p/mo-56749) | The sumset of two finite integer intervals starting at zero is the interval up to the sum of their endpoints. | Lean type and axiom check plus project lint |
| [mo-65664](https://lefttosolve.com/p/mo-65664) | An integer is nonnegative exactly when it is a sum of four integer squares. | Lean type and axiom check plus project lint |
| [mo-69588](https://lefttosolve.com/p/mo-69588) | For a nonpositive coefficient J the only real solution of J arctan(x) = x is zero. | Lean type and axiom check plus project lint |
| [mo-75496](https://lefttosolve.com/p/mo-75496) | Young’s product inequality holds for nonnegative reals and conjugate exponents. | Lean type and axiom check plus project lint |
| [mo-76496](https://lefttosolve.com/p/mo-76496) | There exists an ultrafilter on the natural numbers extending the cofinite filter. | Lean type and axiom check plus project lint |
| [mo-87914](https://lefttosolve.com/p/mo-87914) | From f = g²+h² one obtains f ≥ g² ≥ 0 and the two possible square-root signs for h. | Lean type and axiom check plus project lint |
| [mo-98197](https://lefttosolve.com/p/mo-98197) | For every singular real symmetric 3×3 matrix, the specified quadratic form is the square of the difference of its two remaining eigenvalues. | Lean type and axiom check plus project lint |
| [oeis-a000079.R1.H2.R1.H1](https://lefttosolve.com/p/oeis-a000079.R1.H2.R1.H1) | For all 57 listed residue classes modulo 8,192, every positive integer in a class drops below its starting value after at most 21 ordinary Collatz steps. | Lean type and axiom check plus project lint |
| [oeis-a003313.R1.H1](https://lefttosolve.com/p/oeis-a003313.R1.H1) | An exhaustive check of addition-chain prefixes proves the Knuth–Stolarsky lower bound for every target from 1 through 31. | Project checker |
| [oeis-a192993.R2.H1](https://lefttosolve.com/p/oeis-a192993.R2.H1) | Two distinct positive representations of the same integer by x² + D u² in the specified sector exclude a prime and twice an odd prime. | Project checker |
| [oeis-a336992](https://lefttosolve.com/p/oeis-a336992) | The first three component-gap counts from the bounded Collatz orbit construction are 0, 0 and 1. | Lean type and axiom check plus project lint |
| [oeis-a354255.R1.H1](https://lefttosolve.com/p/oeis-a354255.R1.H1) | An even entry in Sloane’s Two-Up sequence excludes another even entry at every index through twice its own index. | Project checker |
| [oeis-a384327](https://lefttosolve.com/p/oeis-a384327) | Shortest return lengths in the specified add-one/Collatz graph are 2, 2 and 3 for starts 1, 2 and 3. | Lean type and axiom check plus project lint |
| [oeis-a387947.R2.H1.R1.H1](https://lefttosolve.com/p/oeis-a387947.R2.H1.R1.H1) | Explicit prime-pair and prime-divisor certificates cover all 1,450 odd integers from 101 through 2,999 in this step of A387947. | Project checker |
