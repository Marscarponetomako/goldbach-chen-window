# Lean companion to the signed midpoint-window bound

This package accompanies *A double-sieve bound for a signed count in a short Goldbach window*. The default target `MidpointSelberg` imports the seed, progression, debit and coefficient proofs. [Zenodo record 24854295](https://doi.org/10.5281/zenodo.24854295)

## What the kernel proves

`MidpointEnclosure.paper_coefficient` proves, without mathematical hypotheses, the numerical inequality at the end of §5 for the **real definite integrals** in the paper. In the paper's notation it gives

\[
D+\frac{2}{c}\log\frac{c-y}{y}\;\ge\;0.0000515753713,
\qquad c=297/800,\quad y=0.185769.
\]

`MidpointGrid` evaluates the three 16,384-cell integer sums with kernel reduction and proves the bounds for the real logarithms. A second certificate in `MidpointEnclosure` bounds the integrands by three rational polynomials of degree five after affine changes of variable. Their signs follow from identities in the Bernstein basis on the unit interval. Exact integration and a bound for the logarithmic series prove that the real correction is at least the certified grid value. This independently checks the direction relating the real integral to the numerical lower bound.

`MidpointWindow` defines the midpoint interval with its open left and closed right endpoints, the squarefree rough complements, the quadratic character, the normalization and the signed count. It proves the marked-row inequality for every mark count, the monotonicity in the cutoff, positivity of the singular series, and the uniform bound \(b_q\ge 2/5\) for primes \(q\ge 7\).

## Scope of the counting theorem

`MidpointRows.finite_row_sieve` proves, for each actual window, the integer inequality

\[
2\,\#\mathrm{seed}-\mathrm{debit}\;\le\;2F_q(0.185769).
\]

The seed retains the original prime condition, squarefreeness, allowed residue and the initial roughness cutoff. The debit sums over prime factors of actual complements. Its outer weights are one for the least-factor subtraction and two for the inert marks; in modified rows each unordered triple of distinct auxiliary factors is counted once. The unconditional proof covers repeated inert marks and the complement with no marks.

`MidpointRows.signed_window_of_sieve_bounds` takes two remaining analytic estimates: a lower bound for that seed (`SeedLower`) and an upper bound for that explicit sum (`DebitUpper`). The Lean proof assembles the estimates with a uniform error budget. Deriving both estimates from short-interval prime distribution, the dimension-one linear sieve, and the marked-triple large sieve remains open in this package.

`MidpointRows.timofeev_range` verifies the window-length and total-modulus inequalities in the short-interval distribution theorem, including the auxiliary factor \(q\) and the constant \(1/8\) in the window length. The distribution theorem itself remains an external mathematical input. [Timofeev's theorem](https://doi.org/10.1070/IM1988v030n02ABEH001013)

`MidpointRows.marked_distribution_error` transfers an unweighted error bound to squarefree marked moduli under an explicit pointwise envelope and harmonic budget. Its proof uses `divisorTupleCount_squarefree` and `divisorTuple_harmonic_le` from the workbench. The selected upstream proofs are preserved in `WorkbenchDivisorTuples.lean`, with a local namespace and narrower imports. [Pinned workbench source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean)

`MidpointEnclosure.signed_window` and `MidpointEnclosure.signed_window_positive` take one analytic input, `MidpointWindow.RowEstimate B`, in addition to \(B>0\). This input is the uniform lower estimate for the actual signed count assembled from the linear-sieve rows and marked triples in §§2–4. Its proof in the paper uses short-interval distribution, the linear sieve and the sifted-set large sieve. Those analytic estimates remain to be formalized. The Lean implication retains every sufficiently large even \(N\), all eligible auxiliary primes and every cutoff between \(9/50\) and \(0.185769\). The count can include complements with at least three prime factors.

## Initial lower sieve

* `MidpointSeed.square_loss_small` bounds the loss from imposing squarefreeness by any fixed positive multiple of $U$, eventually and uniformly in $q$. For integers $2\le a<N^{49/500}$ the finite bound is $h/(a-1)+\lfloor\sqrt N\rfloor$. It uses the diameter of the actual short interval when counting multiples of squares.
* `MidpointSeed.finite_seed_rosser` applies the workbench's lower Rosser weight to the actual prime sample. Its main term uses the exact interval logarithmic integral; its error sums absolute progression errors over squarefree moduli below the level. `modulus_errors` proves that distinct supported prime sets have distinct moduli.
* `MidpointSeed.seedError_of_AP` transfers estimates for reduced classes modulo $qd$ to that sum. It proves explicitly that moduli sharing a factor with $qN$ contribute zero. `prime_error_of_theta` removes logarithmic prime weights using the full window and an explicit endpoint-variation term. `log_variation_small` proves the summed variation is $o(U)$, and `seed_error_small_of_thetaMean` absorbs the whole remainder under the stated fixed-window mean.
* `seedLower_of_main_and_theta` derives `SeedLower` from the normalized Rosser main-term bound and `ThetaMean B level` at a common admissible level. The required prime-distribution estimate is pointwise in the window position. The workbench's `ShortProgressionsMeanTheta` integrates over starting points. [Workbench theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/Goldbach/ShortProgressionsMeanTheta.lean)

`seedMain_factor` separates the exact interval prime mass from a finite Rosser density. Each supported modulus coprime to $Nq$ contributes the product of $1/(p-1)$ over its prime divisors. The remaining sharp lower bound concerns this explicit weighted sum. `prime_power_loss` bounds the excess of the von Mangoldt count over the prime-only count by $2\sqrt N\log N$ in each class of the actual window. `thetaMean_of_psiMean` sums that loss using the explicit modulus cutoff.

## Marked upper rows

* `MidpointDebit.debit_eq_row_costs` writes the actual debit as a sum over outer marks with their original weights. Each modified row has a base count, a single-mark credit, and a count of unordered triples.
* `triple_fibers_eq` counts those triples by either complements or prime triples. `triple_reciprocal_bound` proves the uniform upper bound $(\log(z/u)+K/\log N)^3/6$ for their reciprocal weights. Both the second Mertens theorem and the factorial inequality are imported workbench proofs. The proof accounts for a prime exactly at the lower endpoint. [Workbench source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/Goldbach/RoughFifthMass.lean)
* `selberg_error_scale` bounds the optimal Selberg error factor $R^2(1+\log R)^4$ by $h/(qd\log^3 N)$ for the actual product of four marked primes. `sifted_upper_at_radius` applies the workbench sieve assuming its explicit local remainder estimate. `normalizer_eq_subsetDen` and `local_retention` handle the truncated denominator and the loss from changing a single local weight. [Workbench sieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean)

* `local_count_regular`, `local_count_marked`, and `local_count_auxiliary` give the local forbidden-residue counts for the forms $m=s+qj$ and $N-dm$. `marked_joint_remainder_le_two_pow` proves that for a squarefree divisor $e$ the count on every translated progression-parameter interval differs from its product density by at most $2^{\omega(e)}$, under the stated local coprimality conditions. This uses the workbench’s finite CRT identities and exact discrepancy for a periodic set. [Workbench CRT proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a51b8ad60d44c89ea88a2bae2b1c51620d50ebe9/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean)

The upper bound for each fixed marked progression remains to be established with the paper’s leading constant. It requires applying the two-form construction to each actual marked fiber and proving the reference-denominator asymptotic. The unmodified and single-mark rows also need their sharp linear-sieve estimates, the nonresidue prime sums and the passage to the integrals. The uniform signed-count theorem continues to require `SeedLower` and `DebitUpper`.

## Rebuild

Use Lean `v4.36.0` (compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the unpacked directory run

```sh
lake exe cache get
lake build
```

The modules print the axioms of the coefficient and counting theorems during compilation. The computational proofs use Lean's kernel. Original companion code is MIT licensed. The `Workbench*.lean` excerpts use the Apache-2.0 license in `LICENSE-workbench.txt`; their file headers record the source revisions and credits.
