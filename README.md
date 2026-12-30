# Forcing long progressions from shorter ones

A Lean 4 proof of [Erdős Problem 179](https://www.erdosproblems.com/179). Write $F(s,k,n)$ for the least count of increasing $s$-term arithmetic progressions that forces a $k$-term progression in **every** set of $n$ integers. These are sets of distinct integers. The difference of a progression is positive and each progression counts once.

For every fixed $3\le s<k$,

$$
F(s,k,n)=o(n^2),\qquad
\lim_{n\to\infty}\frac{\log F(s,k,n)}{\log n}=2.
$$

Thus for any fixed positive fraction of $n^2$, fewer short progressions suffice once $n$ is large enough. Yet **no fixed exponent below two** bounds the threshold. For example, $F(3,4,n)$ eventually exceeds $n^{1.99}$ and eventually falls below $n^2/1000$.

[Lengths.lean](Lengths.lean#L76-L89) proves both statements together. [The mathematical proof](Proof.md) includes the quantitative estimates and the connection to the problem as published.

## What varies with the lengths

| Result | Lean statement |
| --- | --- |
| The definition uses natural numbers. Translation gives exactly the same least threshold for arbitrary integers. | [Integers.least](Lengths/Integers.lean#L135) |
| The subquadratic estimate holds uniformly over short lengths at least three when the target is fixed. | [subquadratic](Lengths.lean#L53) |
| If $2\le s(n)<k(n)$ eventually and $\log s(n)/\log n\to0$, the logarithmic limit remains two. There is no growth condition on $k(n)$. | [log_limit](Lengths/Scale.lean#L115) |
| In dimension $a$, if $s(sd)^a\le n$ and $d>0$, then $(a(d-1)^2+1)^3 F(s,k,n)>d^{2a}$ for $2\le s<k$. | [moments](Lengths/Moments.lean#L121) |

The cases $s=1,2$ behave differently. Counting each point as one singleton, $F(1,k,n)=n+1$ and $F(2,k,n)=\binom n2+1$ for $k\ge3$. For $k=2$, the singleton threshold is zero if $n\ge2$ and $n+1$ otherwise. These cases are in [Basic.lean](Lengths/Basic.lean#L172) and [Lengths.lean](Lengths.lean#L91).

## Quantitative comparison

Write $r=r_k(n)$ for the largest size of a $k$-progression-free subset of $\{0,\ldots,n-1\}$. For $3\le s<k$, $n\ge s$ and every positive integer $m$,

$$
c_{m,s}\left(\frac rn\right)^{(1+2/m)(s-2)}
<
\frac{F(s,k,n)}{n^2}
\le
\frac{1}{n^2}+C\left(\frac rn\right)^{1/21}.
$$

Here $C$ is absolute. Lean proves the integer inequalities with explicit constants in [lower_comparison](Lengths/Comparison.lean#L96) and [upper_comparison](Lengths/Extremal.lean). For fixed $s$ the lower exponent can be made arbitrarily close to $s-2$ by increasing $m$. Its constant depends on $m$.

Jacob Fox and Cosmin Pohoata proved the fixed-length results in [*Sets without k-term progressions can have many shorter progressions*](https://arxiv.org/pdf/1908.09905v2#page=2). For the **maximum count** $F-1$, their Theorem 1.2 uses exponent $2(s-2)$ below, and its proof gives $1/25$ above. The proofs here use a product with a sphere for the lower comparison and a three-edge count with level sets for the upper comparison. See [Proof.md](Proof.md) for the one-unit convention, the constants and the proofs.

## Check the formalization

Use [Elan](https://lean-lang.org/install/) with Lean 4.36.0. [The Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. Run these commands in the repository root.

```sh
sha256sum -c Vendor.sha256
lake exe cache get
lake build
lake env lean Audit.lean
ulimit -s 65536
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Lengths
```

[Audit.lean](Audit.lean) prints the axioms used by 34 declarations. The expected list for each is `propext`, `Classical.choice` and `Quot.sound`. The Python examples are independent checks. They require Python 3.10 or later and only the standard library.

```sh
python3 examples.py
python3 paths.py
python3 comparison.py
```

## Sources and license

Paul Erdős, *Problems and results on combinatorial number theory*, in *A Survey of Combinatorial Theory* (1973), pp. 117–138, especially p. 119. See [Thomas Bloom's problem page](https://www.erdosproblems.com/179) for the threshold notation and the two specific questions.

The formalization in `Lengths` and its examples are by [draconitic-labs](https://github.com/draconitic-labs). For earlier formalizations of the two questions with $s=3$, see [plby](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ComparatorChallenges/ErdosProblems/Erdos179.lean) and [dawncx0825](https://github.com/dawncx0825/JSP000173-progressions/tree/41dec10a25aae73ddca9f6ccf8ba0950267c57fb).

The density input to the upper limit is [Gabriel Dahia's formalization of Szemerédi's theorem](https://github.com/LeanPool/lean-pool/blob/16417efff650b687020d160fc979a3d9a302c598/LeanPool/DensityHalesJewett/Solution.lean). The 21 Lean source files under `LeanPool/` and the [Apache 2.0 license](LICENSE) are unchanged from that revision. [Vendor.sha256](Vendor.sha256) records their hashes. The remaining source is also released under Apache 2.0.
