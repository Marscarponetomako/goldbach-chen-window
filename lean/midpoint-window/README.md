# Lean companion to the signed midpoint-window bound

This package accompanies *A double-sieve bound for a signed count in a short Goldbach window*. Its default targets are `MidpointSeedLower` and `MidpointDebitConvolution`. [Zenodo record 24854295](https://doi.org/10.5281/zenodo.24854295)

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

To complete the triple cost, identify the arithmetic rectangle with the harmonic convolution of the product of these local kernels, evaluate its mass and pass from the reference denominator to each actual marked fiber. The direct and single-mark rows also require sharp sieve bounds, nonresidue prime sums and the passage to the row integrals.

## Debit kernel modules

Six modules added on 2026-12-06 address the first half of that gap: `MidpointDebitKernel`, `MidpointDebitKernelSum`, `MidpointDebitKernelMass`, `MidpointDebitKernelSelberg`, `MidpointDebitKernelEuler` and `MidpointDebitKernelBridge`. Every theorem named below compiles with Lean `v4.36.0` and depends only on `propext`, `Classical.choice` and `Quot.sound`, or on `propext` alone. The hashes and the axiom records are in `verification.txt`. Two of the statements one would expect to hold do not: the naive rectangle identity is disproved with a minimal counterexample, and the labels of the paper fail the local summability test. Where a global consequence is not formalized, this is said explicitly.

### The rectangle as a harmonic convolution

`MidpointDebitKernel.localK_sum` proves the local coefficient identity

\[
\sum_{i<3}\sum_{j<3}\mathrm{localK}(p,a,b,i,j)\,x^iy^j=(1-x/p)(1-y/p)(1+a\,x+b\,y),
\]

and `localK_mass` evaluates it at $x=y=1$, giving $(1-1/p)^2(1+a+b)$. The coefficients at $(2,0)$, $(0,2)$, $(2,1)$ and $(1,2)$ are $-a/p$, $-b/p$, $a/p^2$ and $b/p^2$, which are nonzero unless the corresponding label vanishes. The kernel is therefore not supported on squarefree pairs.

`MidpointDebitKernelSum.labelA_eq_kernel_sum` proves that for squarefree coprime $s$ and $t$ the labelled rectangle weight is the two-dimensional divisor sum of the kernel,

\[
A(s,t)=\sum_{a\mid s}\sum_{b\mid t}\frac{K(a,b)}{(s/a)(t/b)},
\]

and `labelA_sum_eq_kernel_sum` sums this over squarefree coprime $s\le X$ and $t\le Y$. `kernel_harmonic_rectangle` proves that the same double divisor sum taken over all pairs $s\le X$, $t\le Y$ equals

\[
\sum_{a\le X}\sum_{b\le Y}K(a,b)\,H_{\lfloor X/a\rfloor}\,H_{\lfloor Y/b\rfloor}.
\]

### The labels of the paper fail the local summability test

With `firstLabel` and `secondLabel` of `MidpointDebitRectangle`, the local factors of the kernel fail the test that makes an Euler product converge. The modules prove the local statements below; the passage from them to the divergence of the absolute product and to a vanishing total mass is not formalized here.

* `MidpointDebitKernelMass.localMass_kernel_aboveZ` proves that above $Z$ the local mass is exactly $1-1/p$, and `localMass_kernel_aboveZ_lt` proves that this is strictly smaller than the cutoff-free value $1-1/p^2$. The Euler product for the total mass therefore has the tail factors $\prod_{p>Z}(1-1/p)$; that this product vanishes follows from the classical divergence of $\sum 1/p$ and is not formalized in these modules.
* `localAbs_aboveZ_eq` proves that above $Z$ the absolute local mass is exactly $1+1/p+2/(p(p-1))+2/(p^2(p-1))$, and `localAbs_kernel_aboveZ` proves the weaker bound $1/p\le\mathrm{localAbs}$. The absolute local masses are therefore not $1+O(1/p^2)$ there, so the absolute Euler product cannot converge; the divergence itself is again not formalized in these modules.
* `localMass_sel_div_free` isolates the mechanism: the $P_0$-cutoff in `labelWeight` replaces the local mass above $P_0$ by $1-1/p^2$, and the Selberg local mass differs from the cutoff-free one by the factor $p(p-1)/((p-2)(p+1))=1+O(1/p^2)$.

The labels that do work are the Selberg labels, which carry no cutoff at all:

```lean
def hSel1 (p : ℕ) : ℝ := if p = 2 then 0 else 1 / ((p : ℝ) - 2)
def hSel2 (p : ℕ) : ℝ := if p = 2 then 1 else 1 / ((p : ℝ) - 2)
```

`localMass_sel_twin` proves that at an odd prime the local mass is exactly $1/(1-1/(p-1)^2)$, and `localMass_sel_two` proves that it is $1/2$ at $p=2$. `singularSeries_two` proves $\mathfrak S(2)=2\cdot\mathrm{twinProduct}$ and `one_div_singularSeries_two` rewrites $1/(2\cdot\mathrm{twinProduct})$ as $1/\mathfrak S(2)$. `localAbs_sel_eq_collected` and `localAbs_sel_le` prove that at an odd prime the absolute local mass is

\[
1+\frac{7p+4}{p^2(p-2)}\le 1+\frac{25}{p^2},
\]

with equality at $p=3$.

### The Euler product for the Selberg kernel

`MidpointDebitKernelEuler.kern_summable` proves that a summable local absolute defect implies absolute summability of the global kernel on $\mathbb N^+\times\mathbb N^+$, and `selberg_kern_summable` discharges that hypothesis for the Selberg labels. `kern_tsum_eq_tprod` proves that the total mass is the infinite product of the local masses, and `selberg_kern_mass` applies it to the Selberg labels, with `selberg_mass_multipliable` supplying the multiplicability of the local masses. `selberg_localMass_eq` identifies each factor as $(1-1/p)^2(1+\mathrm{hSel1}\,p+\mathrm{hSel2}\,p)$. `selberg_kern_mass_finite` gives the finite form $\prod_{p\in T}1/(1-1/(p-1)^2)$ over a finite set of odd primes.

`MidpointDebitKernelSelberg` repeats the rectangle identity for these labels in `labelSelA_eq_kernelSelK_sum`, `labelSelA_sum_eq_kernelSelK_sum` and `kernelSelK_harmonic_rectangle`. The statements `h1_eq_hSel1`, `h2_eq_hSel2`, `kernelSelK_eq_kernelK` and `labelSelA_eq_labelA` prove that the two kernels agree wherever $2<p\le Z$ and $p\le P_0$.

### The naive rectangle identity is false

The identity that the full double sum over $1\le s\le X$ and $1\le t\le Y$ equals the harmonic convolution is not true. `MidpointDebitKernelBridge.naive_equality_fails` proves the minimal counterexample: with $X=Y=2$ and constant labels the full pair sum is $4$ and the coprime squarefree sum is $3$. The difference is the pair $(2,2)$, which is squarefree but not coprime. The theorems `naive_equality_at_one_one`, `naive_equality_at_one_two` and `naive_equality_at_two_one` prove that the identity does hold at the three smaller rectangles, so the counterexample is minimal.

Three correct statements replace it.

* `fullPairSum_eq_coprimeSqfreeSum_add_defect` proves the additive form at the truncated level: the full pair sum is the coprime squarefree sum plus `defectSum`.
* `eulerAll_eq_eulerCoprime_mul_correction` proves the multiplicative form at the Euler level over a finite set of primes,
  \[
  \prod_p(1+h_1)(1+h_2)=\prod_p(1+h_1+h_2)\prod_p\Bigl(1+\frac{h_1h_2}{1+h_1+h_2}\Bigr),
  \]
  with `euler_factor_correction` as the local statement. This form has no truncation in $s$ and $t$.
* `harmonic_convolution_eq_coprimeSqfree_add_defect` proves the exact bridge: the harmonic convolution equals the coprime squarefree rectangle sum plus the kernel divisor sums over the remaining pairs. `selberg_local_correction_eq_localMass` proves that for the Selberg labels the correction factor at an odd prime is $(p-1)^2/(p(p-2))$, which is exactly `localMass p (hSel1 p) (hSel2 p)`.

`reference_rectangle` and `labelled_rectangle_le` remain valid as stated, because `labelledPairs` already restricts to disjoint, hence coprime, prime sets; the counterexample above concerns the full pair sum, not the coprime squarefree one. The unconditional weaker statements are `coprimeSqfreeSum_le_fullPairSum`, `coprimeSqfreeSum_le_fullPairSum_of_primes` and `labelledPairs_sum_le_eulerCoprime`. Any downstream use of `harmonic_rectangle_limit` that reads its limit as the rectangle sum of the paper must first subtract the defect or divide by the correction factor.

Two details matter when the labels are changed. Since `hSel1 0 = -1/2`, nonnegativity of the Selberg labels holds only at primes; `hSel1_nonneg_prime` and `hSel2_nonneg_prime` are the usable statements. The full pair sum must be taken over `posRange`, that is $1\le s$, and not over `Finset.range (X + 1)`: `labelProd h 0 = 1`, since `0` has no prime factors, while `squarefree_zero_false` proves `¬ Squarefree 0`, so a zero coordinate contributes to the full sum but not to the coprime squarefree sum.

### What these modules do not prove

* The identification of the infinite product with $1/\mathfrak S(2)$. `selberg_kern_mass` gives the total mass as the infinite product of the local masses and `selberg_kern_mass_finite` gives the finite twin-product form, but the passage from the product over all primes to $1/\mathfrak S(2)$ is not formalized.
* The lower bound for the reference denominator, $G_{\mathrm{ref}}(R)\ge(1/\mathfrak S(2)-\varepsilon)\log Z\log(R/Z)$. The project has the upper-bound direction in `reference_rectangle` and `local_retention`; the lower bound needs a Mertens-type estimate, a count of $Z$-rough numbers, the limiting value of the twin product and an optimization of the Selberg weights.
* The label-independent form of the Selberg bridge. The statement that `pairWeight` on coprime squarefree pairs is the kernel divisor sum is proved for `kernelK P₀ Z` through `labelA_eq_kernel_sum`, and its Selberg instance is obtained only where the two kernels agree.
* The composition with `harmonic_rectangle_limit`. `selberg_kern_summable` supplies the required absolute summability, but the composition itself is not written.
* The three steps that return to `DebitUpper B`. They pass through `debit_eq_row_costs`, `rowCost` and `triple_cost_of_marked_count`, and the remaining input is the `marked` lemma of the paper, which uses `sifted_upper_at_radius`, `normalizer_eq_subsetDen`, `local_retention` and `marked_joint_remainder_le_two_pow`.

## Sources of the sharp sieve

The `WorkbenchSuzuki01` through `WorkbenchSuzuki12` modules follow the source blocks of `RoughFifthMass.lean`, incorporating subfish-zhou/goldbach-lean at `9d4c3a4010d42aedd9e7231bf94386019cfffccc`, including work by Nous Research. `WorkbenchSuzuki13` carries the amplitude proof from `CentralPrimeAlmostPrimeSeven.lean`. `WorkbenchLocalProduct` reuses the local-product section of `RoughFifthMass.lean`, and `WorkbenchThirdMertens` uses the Mertens proof in `FareySemiprimeFactorRectangle.lean`. These workbench sources are pinned to `064e51fa1ca0f23779381a45da25e4ec4f2944fb`. The split follows complete upstream proof sections so the shared compiler can check them sequentially. [Pinned workbench tree](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/064e51fa1ca0f23779381a45da25e4ec4f2944fb/lean/Conjectures/Goldbach)

## Rebuild

Use Lean `v4.36.0` (compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The package name in `lakefile.toml` and `lake-manifest.json` is `midpoint_window`, since Lake `v4.36.0` rejects the hyphenated form. From the unpacked directory run

```sh
lake exe cache get
lake build
```

The default targets are `MidpointSeedLower`, `MidpointDebitConvolution` and the six debit kernel modules. The modules print the axioms of the coefficient and counting theorems during compilation. The computational proofs use Lean's kernel. Original companion code is MIT licensed. The `Workbench*.lean` excerpts use the Apache-2.0 license in `LICENSE-workbench.txt`; their file headers record the source revisions and credits.
