# Lean companion to the signed midpoint-window bound

This package accompanies *A double-sieve bound for a signed count in a short Goldbach window*. Its default targets cover the initial sieve, the weighted debit assembly and the kernel and reference-denominator audit. [Zenodo record 24854295](https://doi.org/10.5281/zenodo.24854295)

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

`MidpointSeed.signed_window_of_timofeev_and_debit` proves the signed bound from `TimofeevEstimate`, `DebitUpper B` and `0 < B`. The former is the published distribution theorem stated as a Lean proposition. The latter is the remaining paper-specific analytic estimate. The repository supplies the deduction of `SeedLower B`.

`MidpointRows.timofeev_range` verifies the window-length and total-modulus inequalities in the short-interval distribution theorem, including the auxiliary factor \(q\) and the constant \(1/8\) in the window length. The distribution theorem itself remains an external mathematical input. [Timofeev's theorem](https://doi.org/10.1070/IM1988v030n02ABEH001013)

`MidpointRows.marked_distribution_error` transfers an unweighted error bound to squarefree marked moduli under an explicit pointwise envelope and harmonic budget. Its proof uses `divisorTupleCount_squarefree` and `divisorTuple_harmonic_le` from the workbench. The selected upstream proofs are preserved in `WorkbenchDivisorTuples.lean`, with a local namespace and narrower imports. [Pinned workbench source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean)

The signed theorem retains every sufficiently large even integer, every eligible auxiliary prime, and every real cutoff between $9/50$ and $0.185769$. Its sample includes complements with three or more prime factors.

## Initial lower sieve

* `MidpointSeed.square_loss_small` bounds the loss from imposing squarefreeness by any fixed positive multiple of $U$, eventually and uniformly in $q$. For integers $2\le a<N^{49/500}$ the finite bound is $h/(a-1)+\lfloor\sqrt N\rfloor$. It uses the diameter of the actual short interval when counting multiples of squares.
* `MidpointSeed.finite_seed_rosser` applies the workbench's lower Rosser weight to the actual prime sample. Its main term uses the exact interval logarithmic integral; its error sums absolute progression errors over squarefree moduli below the level. `modulus_errors` proves that distinct supported prime sets have distinct moduli.
* `MidpointSeed.seedError_of_AP` transfers estimates for reduced classes modulo $qd$ to that sum. It proves explicitly that moduli sharing a factor with $qN$ contribute zero. `prime_error_of_theta` removes logarithmic prime weights using the full window and an explicit endpoint-variation term. `log_variation_small` proves the summed variation is $o(U)$, and `seed_error_small_of_thetaMean` absorbs the whole remainder under the stated fixed-window mean.
* `thetaMean_at_seedLevel` specializes Timofeev's full modulus sum to this very window, including the auxiliary modulus, prime powers, and the integer level $D=\lfloor N^c/(64(\log N)^{2B+67})\rfloor$. The publication takes a maximum over interval positions before summing over moduli. The Lean deduction takes `TimofeevEstimate` explicitly. [Published formula](https://www.mathnet.ru/eng/im1297)

`density_lower` proves the sharp first-interval Rosser bound for the actual prime sets after deleting the divisors of $Nq$. `normalized_euler` and `eulerScale_limit` supply the singular-series normalization uniformly in $q$. `sharp_seed_main` gives the coefficient $(2/c)\log((c-x_0)/x_0)$ with arbitrarily small fixed loss, using only the standard Lean axioms. `seedLower_of_timofeev` then gives the seed count under the single explicit published estimate.

## Marked upper rows

* `MidpointDebit.debit_eq_row_costs` writes the actual debit as a sum over outer marks with their original weights. Each modified row has a base count, a single-mark credit, and a count of unordered triples.
* `triple_fibers_eq` counts those triples by either complements or prime triples. `triple_reciprocal_bound` proves the uniform upper bound $(\log(z/u)+K/\log N)^3/6$ for their reciprocal weights. Both the second Mertens theorem and the factorial inequality are imported workbench proofs. The proof accounts for a prime exactly at the lower endpoint. [Workbench source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/Goldbach/RoughFifthMass.lean)
* `selberg_error_scale` bounds the optimal Selberg error factor $R^2(1+\log R)^4$ by $h/(qd\log^3 N)$ for the actual product of four marked primes. `sifted_upper_at_radius` applies the workbench sieve assuming its explicit local remainder estimate. `normalizer_eq_subsetDen` and `local_retention` handle the truncated denominator and the loss from changing a single local weight. [Workbench sieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/159a159a7976ed2d17e4fcb403dbabdd76eb1162/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean)

* `local_count_regular`, `local_count_marked`, and `local_count_auxiliary` give the local forbidden-residue counts for the forms $m=s+qj$ and $N-dm$. `marked_joint_remainder_le_two_pow` proves that for a squarefree divisor $e$ the count on every translated progression-parameter interval differs from its product density by at most $2^{\omega(e)}$, under the stated local coprimality conditions. This uses the workbench’s finite CRT identities and exact discrepancy for a periodic set. [Workbench CRT proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a51b8ad60d44c89ea88a2bae2b1c51620d50ebe9/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean)

`reference_rectangle` bounds the actual two-label squarefree rectangle by the finite reference denominator. The factor at two and the one-label rule above $Z$ appear explicitly. `tail_kernel_polynomial` and `summable_odd_prime_defects` give the local polynomial and a summable bound for its nonconstant coefficients. `harmonic_rectangle_limit` proves the double harmonic limit for an absolutely summable kernel and independently growing sides.

The theorem `marked_fiber_from_rectangle` transfers a positive lower bound $M$ for the reference rectangle to the actual count for fixed marked product $d$. Write $h=H/8$ and $J(n)=\prod_{p\mid n,\,p>2}(p-2)/(p-1)$. The kernel proves the upper bound

$$
\frac{b_q h}{d J(N)J(d)M} + \frac{|C_q| h}{d q}\frac{2}{(\log N)^3}.
$$

The discretized cutoff satisfies $Z+1\le N^a$, and the sides obey $ZY\le R$. The theorem retains the original midpoint window, even integer, allowed auxiliary prime and marking range. The proof applies the workbench Selberg sieve and its finite interval discrepancy to the actual progression, computes its forbidden classes, and compares its truncated denominator with the labelled rectangle. It also proves $\mathfrak S(N)J(N)=2C_2$ exactly. With $W=N^{cu/2}$, `four_mark_retention` gives $J(d)\ge (1-1/(W-1))^4$ uniformly for the four marked primes.

For the reference rectangle, `cleanBox_density` computes the harmonic density after excluding a fixed set of primes. `clean_coprime_squarefree_lower` bounds the total relative loss from squares on either side and from common primes above $K$ by $3/K$. `lift_small_labels` inserts the surviving pairs without duplication. The finite Euler product and its limit give `reference_rectangle_sharp`. For any positive tolerance it reaches the coefficient $1/(2C_2)$ within that tolerance, uniformly once both rectangle sides exceed a common threshold. [Finite-prime rectangle proof](rectangle-lower-bound.md)

`marked_fiber_sharp` proves the paper's §4 marked-triple lemma. For every fixed $B\ge0$ and $\varepsilon>0$, every sufficiently large even $N$, every eligible $q$, every modified outer prime $r$ and every unordered auxiliary triple, the actual fiber is at most

$$
(1+\varepsilon)\frac{b_q U}{d\,a(\rho-a)}.
$$

`marked_row_cubic_upper` sums this inequality with the exact unordered-triple factor $1/6$. The remaining direct upper rows, the modified base counts and the single-mark credit still have to be combined to prove `DebitUpper`; the outer nonresidue prime sums are now handled in `MidpointOuterPrimes`.

## Audit of the rectangle argument in §4

The first label `firstLabel P₀ Z p` vanishes above $Z$. The original manuscript applied an infinite convolution with that cutoff still in place. The exact label definitions are unchanged. `localMass_kernel_aboveZ` yields $1-1/p$, and `localAbs_aboveZ_eq` evaluates the corresponding absolute local mass. `paper_kernel_not_absolutely_summable` proves the global failure directly on the indices $(p,1)$, where the coefficient has absolute value $1/p$. It uses the divergence of the prime reciprocal sum. No signed sum is inferred for that kernel.

`naive_equality_fails` distinguishes the unfiltered product of the two label weights from their coprime squarefree sum. At $(X,Y)=(2,2)$ with both labels constant one, the values are $4$ and $3$. The excess term is $(2,2)$. The theorem compares `fullPairSum` with `coprimeSqfreeSum`. It does not compare the coprime squarefree sum with the convolution of the correctly supported arithmetic coefficients. `pairWeight_eq_kern_divisors` gives the divisor identity on the coprime squarefree support for arbitrary labels.

The proof of the actual reference denominator uses the finite-prime argument in the preceding section. `reference_denominator_sharp` proves the lower bound with coefficient $1/\mathfrak S(2)-\varepsilon$ and the real logarithm $\log(R/Z)$, with uniform integer endpoint thresholds. Independently, the cutoff-free Selberg labels have an absolutely summable kernel. `selberg_kern_mass_singular` identifies its mass with $1/\mathfrak S(2)$ and `selberg_normalized_convolution_limit` supplies its two-variable limit. The larger cutoff-free weights on the second coordinate at primes above $Z$ are not used as a lower bound for the actual denominator.

The formalization of the final debit goes through `debit_le_base_add_cubic` and `debitUpper_of_remaining_rows`, which reduce `DebitUpper B` to the two fields of `RemainingDebitRows B`.

`MidpointOuterPrimes` discharges the `outer_cubic` field. `markExponent_eq_aMark` and `rho_eq_rhoMark` identify the discrete exponents with the integrand of `cubicCoefficient`, and `cubicCoefficient_eq` rewrites that integral as $(\log(z/u))^3$ times $\int_{x_0}^{c/2}g(x)\,dx/x$, where $g(x)=1/(a(x)(\rho(x)-a(x)))$. The theorem `outer_cubic_of_weight` then bounds the weighted cubic envelope from the external input `OuterPrimeWeight`, a Mertens-type estimate in arithmetic progressions for the quadratic character modulo $q$, uniform for $q\le(\log N)^B$. It is a Siegel–Walfisz consequence and is not proved in this project. The constant is tight: at $N=10^{40}$ the weighted sum is $52.736702$ against the integral $52.829365$, a ratio of $0.998246$, and without the nonresidue restriction the ratio is $1.052466$, so the density $1/2$ above $N^k$ is essential and no coarser prime-density bound is available.

`MidpointDebitUpper` records the remaining `base_credit` field as the explicit hypothesis `BaseRowCredit`, and `debitUpper_of_external` proves `DebitUpper B` from `OuterPrimeWeight B` and `BaseRowCredit B`. `BaseRowCredit` is the paper's own analysis of the direct and single-mark rows and is not proved here. It needs an upper Selberg main term for `rowBase` and `plainBase`, a lower bound for the single-mark credit, and the comparison of the outer prime sum with `direct x₀`, `direct yStar` and $\int_{x_0}^{c/2}G/((c-x)x)\,dx$.

`MidpointBaseRows` supplies the first of those ingredients in a uniform form. `baseSet N q r cut` collects the pool elements whose outer mark is `r` and whose cofactor is rough past an arbitrary cutoff `cut`; `rowBase_eq_baseSet` and `plainBase_eq_baseSet` identify `rowBase` and `plainBase` as the cases `cut = aCut N r` and `cut = rowCut N r`. `baseSet_upper` is the unconditional finite Selberg bound for such a row, for any `cut` and any `R` with `1 ≤ R ≤ N/2`:

$$
|\mathrm{baseSet}(N,q,r,\mathrm{cut})|\;\le\;\sum_{s\in\mathrm{fiberClasses}(N,r,q)}\left(\frac{H/(rq)+1}{\mathrm{fiberDen}(N,r,s,q,R,\mathrm{cut})}+R^{2}(1+\log R)^{4}\right).
$$

The remaining work for `BaseRowCredit` is the evaluation of this main term against `direct x₀`, together with a sharp lower bound for the single-mark credit. The credit cannot be reached from above: bounding it by the `|T|=1` fiber estimate gives $\log(z/u)\int_{x_0}^{c/2}g(x)\,dx/x=7.94$ against the $0.030003$ that the target constant actually allows, a factor of $265$. The target constant is $2(\mathrm{debitCoefficient}-\mathrm{cubicCoefficient})=11.018290$, while $2\,\mathrm{direct}\,x_0=11.048293$; the difference $0.030003$ is exactly $2(\mathrm{direct}\,yStar+\int_{x_0}^{c/2}G/((c-x)x)\,dx)$.

`TimofeevEstimate` remains the other external input of the signed theorem: `signed_window_of_timofeev_and_debit` takes it, together with `DebitUpper B`, as a hypothesis.

## Sources of the sharp sieve

The `WorkbenchSuzuki01` through `WorkbenchSuzuki12` modules follow the source blocks of `RoughFifthMass.lean`, incorporating subfish-zhou/goldbach-lean at `9d4c3a4010d42aedd9e7231bf94386019cfffccc`, including work by Nous Research. `WorkbenchSuzuki13` carries the amplitude proof from `CentralPrimeAlmostPrimeSeven.lean`. `WorkbenchLocalProduct` reuses the local-product section of `RoughFifthMass.lean`, and `WorkbenchThirdMertens` uses the Mertens proof in `FareySemiprimeFactorRectangle.lean`. These workbench sources are pinned to `064e51fa1ca0f23779381a45da25e4ec4f2944fb`. The split follows complete upstream proof sections so the shared compiler can check them sequentially. [Pinned workbench tree](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/064e51fa1ca0f23779381a45da25e4ec4f2944fb/lean/Conjectures/Goldbach)

## Rebuild

Use Lean `v4.36.0` (compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The package name in `lakefile.toml` and `lake-manifest.json` is `midpoint_window`, since Lake `v4.36.0` rejects the hyphenated form. From the unpacked directory run

```sh
lake exe cache get
lake build
```

The modules print the axioms of the coefficient and counting theorems during compilation. The computational proofs use Lean's kernel. Original companion code is MIT licensed. The `Workbench*.lean` excerpts use the Apache-2.0 license in `LICENSE-workbench.txt`; their file headers record the source revisions and credits.
