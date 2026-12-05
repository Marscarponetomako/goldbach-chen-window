# Lean companion to the signed midpoint-window bound

This package accompanies *A double-sieve bound for a signed count in a short Goldbach window*. The entry point `MidpointRows.lean` imports the coefficient proof and the workbench's divisor-tuple lemmas. Keep the five Lean modules together. [Zenodo record 24854295](https://doi.org/10.5281/zenodo.24854295)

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

## Rebuild

Use Lean `v4.36.0` (compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the unpacked directory run

```sh
lake exe cache get
lake build
```

The modules print the axioms of the coefficient and counting theorems during compilation. The computational proofs use Lean's kernel. The companion code is MIT licensed. The workbench excerpt has its own Apache-2.0 license in `LICENSE-workbench.txt`.
