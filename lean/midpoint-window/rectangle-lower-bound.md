# A finite-prime proof of the reference rectangle lower bound

Let $X=Z$, let $Y$ be the second integer side of the rectangle, and suppose $XY\le R$ with $X,Y\ge1$. Write $W_K(X,Y)$ for the two-label sum in `reference_rectangle` with $P_0=K$ and prime carrier $p\le R$. Fix an integer $K\ge4$ and assume $X\ge K$. The following lower bound suffices for the marked-triple term of §4. Both sides may tend to infinity independently.

$$
\liminf_{X,Y\to\infty}\frac{W_K(X,Y)}{\log X\log Y}
\ \ge\ \left(1-\frac3K\right)
\frac12\prod_{2<p\le K}\frac{(p-1)^2}{p(p-2)} .
$$

All products indexed by $p$ in this note are over primes.

## Removing the large-prime obstructions

Put $P_K=\prod_{p\le K}p$. For positive integers $a,X$, define

$$
H_K(X/a)=\sum_{1\le m\le X/a,\ (m,P_K)=1}\frac1m.
$$

In a pair of these pre-sieved intervals, discard a pair $(m,n)$ when some $p>K$ satisfies $p^2\mid m$, $p^2\mid n$, or $p\mid m,\ p\mid n$. Each condition costs at most $p^{-2}$ times the original product of harmonic sums. For example, division by $p^2$ maps the first exceptional subset into the same pre-sieved first interval, with its harmonic weight multiplied by $p^{-2}$ on reconstructing the original integer. Dividing both coordinates by $p$ gives the third bound. Summing over the three events and the primes costs at most $3/K$ of the original mass, since

$$
\sum_{p>K}p^{-2}\le\sum_{n>K}\left(\frac1{n-1}-\frac1n\right)=\frac1K.
$$

The estimate is relative to each pre-sieved rectangle and holds at finite endpoints. It therefore preserves the small-prime density even when $K$ is subsequently chosen large.

## Inserting the small-prime labels

Choose disjoint subsets $A,B$ of the primes up to $K$, with $2\notin A$, and set $a=\prod_{p\in A}p$, $b=\prod_{p\in B}p$. Give these choices the product $w(A,B)$ of the actual label weights: $1/(p-2)$ for odd primes and $1$ for the second label at $2$. Multiply each surviving cofactor pair by $(a,b)$. This gives a pair of coprime squarefree integers $s=am\le X, t=bn\le Y$. Their prime factors belong to the carrier since $\max(X,Y)\le R$. Every prime in the first coordinate is at most $Z=X$. Their label weight is at least $w(A,B)/(mn)$, since for each $p>K$ its allowed label contributes $1/(p-1)\ge1/p$. The small-prime parts of $s,t$ recover $A,B$ uniquely. Thus the images for distinct choices are disjoint. In particular

$$
W_K(X,Y)\ge (1-3/K)
\sum_{A,B}w(A,B)\,H_K(X/a)\,H_K(Y/b).
$$

For fixed $K,a$, inclusion-exclusion gives

$$
H_K(X/a)=\sum_{e\mid P_K}\frac{\mu(e)}e H_{\lfloor X/(ae)\rfloor}
=\log X\prod_{p\le K}(1-1/p)+O_{K,a}(1).
$$

There are finitely many label choices at this stage. After dividing by the two logarithms, their sum factors. The local multiplier at $2$ is $(1-1/2)^2(1+1)=1/2$; at odd $p\le K$ it is $(1-1/p)^2(1+2/(p-2))=(p-1)^2/[p(p-2)]$. This proves the displayed liminf. Choosing $K$ first for a prescribed loss, then taking both sides large, brings the lower coefficient arbitrarily close to $1/(2C_2)=1/\mathfrak S(2)$, because the twin-prime Euler product is positive and convergent. The thresholds for $X,Y$ may depend on $K$. The estimate holds for both sides above those thresholds with no restriction on their relative rates.

## Lean statements

`clean_coprime_squarefree_lower` and `cleanBox_density` prove the finite tail bound and the harmonic density of each rescaled interval. `lift_small_labels` and `reference_finite_lower` prove that the weighted cofactor pairs embed without overcounting. `smallCoefficient_limit` evaluates the limiting Euler coefficient. `reference_rectangle_sharp` combines these results with the quantifiers stated above. `marked_fiber_sharp` specializes the result to the original midpoint count and `marked_row_cubic_upper` sums the cost in a modified row.
