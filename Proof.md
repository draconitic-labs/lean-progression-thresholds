# Bounds for the progression threshold

Let $3\le s<k$, let $n$ be a positive integer, and put $[n]=\{0,\ldots,n-1\}$. Write $P_s(A)$ for the number of increasing $s$-term arithmetic progressions in a finite set of integers $A$. Write $F=F(s,k,n)$ for the least nonnegative integer such that $P_s(A)\ge F$ forces a $k$-term progression whenever $|A|=n$. Let $r=r_k(n)$ be the maximum cardinality of a subset of $[n]$ without a $k$-term progression. Call such sets $k$-free.

The convention for $F$ matters. The maximum of $P_s(A)$ over $k$-free sets of $n$ integers is $F-1$. Translation permits using nonnegative integers throughout. A set with fewer than $n$ elements can be padded without introducing a $k$-term progression by adjoining one integer at a time greater than twice the old maximum. If this integer ended a progression, it would be at most twice the preceding term. Start with 1 for an empty set. Each progression of length at least two is determined by its first two terms. In particular $1\le F\le 1+\binom n2$.

This is the threshold in [Erdős Problem 179](https://www.erdosproblems.com/179). The proof of [Fox and Pohoata, Theorem 1.2](https://arxiv.org/pdf/1908.09905v2#page=2) compares the maximum count to $r$. We give a finite version with different exponents, and a separate construction for lengths that may grow. Lean proves the finite comparison inequalities and both limiting statements.

## 1. Upper comparison

Put $L(H)=16H(2048H^5)^4+4H$. Then

$$
n(F-1)^{21}\le L(1)(2n^2)^{21}r.
$$

**A restricted sumset.** Suppose $H$ is a positive integer, $A$ is $k$-free, $|A|=n$ and $H P_s(A)\ge n^2$. Take a prime $p>2\max A+4n^4$ and view $A$ as a subset of the group of residues modulo $p$. Join two copies of $A$ by edges $xy$ whenever $x+y\in T=\{2a:a\in A\}$. The first and third terms of each progression give a distinct ordered edge. Thus there are at least $n^2/H$ edges and $|T|\le n$.

Write $N(y)$ for a neighborhood. Let $R$ consist of the left vertices of degree at least $n/(4H)$. At least $3n^2/(4H)$ edges meet $R$. Let $Q$ be the differences with at least $n/(128H^3)$ ordered representations by $T-T$. Then $|Q|\le128H^3n$. For a set $U$ let $b(U)$ count ordered pairs $(x,z)$ in $U^2$ with $x-z\notin Q$. We have

$$
128H^3\sum_y b(N(y))\le n^3.
$$

Indeed, for each pair the common neighbors give distinct representations $(x+y)-(z+y)$. By summing over $y$, some $y$ satisfies

$$
n^2+64H^3 b(N(y))\le 2Hn|R\cap N(y)|.
$$

Fix $B=R\cap N(y)$ and put $b=|B|$. Thus $b\ge n/(2H)$ and $16H b(B)\le b^2$, using $n\le 2Hb$. Discard vertices $x$ of $B$ for which more than $b/(8H)$ elements $z$ of $B$ have $x-z\notin Q$. At least half of $B$ remains. Call it $C$.

For a right vertex $y$ put $w(y)=\max(0,|N(y)\cap B|-\lfloor b/(8H)\rfloor)$. Since $B\subseteq R$, the sum of the weights is at least $nb/(8H)$. For every $x\in C$ the sum $x+y$ has at least $w(y)$ representations in $Q+T$, namely $(x-z)+(z+y)$ with $z\in B\cap N(y)$ and $x-z\in Q$. Define $Y_i=\{y:w(y)>i\}$ for $0\le i<b$. Counting representations one level at a time gives

$$
\sum_i |Y_i+C|\le |Q||T|,\qquad
\sum_i |Y_i|\ge n^2/(16H^2).
$$

Consequently some nonempty $Y=Y_i$ has $|Y+C|\le2048H^5|Y|$. This use of levels counts every edge contribution without a logarithmic factor. The argument uses the same common-neighbor principle as [Fox and Pohoata, pp. 3–4](https://arxiv.org/pdf/1908.09905v2#page=3). The expansion bound here uses paths with three edges and an auxiliary set $Y$.

**Return to an interval.** Put $D=C+C-C-C$. The Plünnecke–Ruzsa inequality in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean) gives

$$
|D|\le (|Y+C|/|Y|)^4 |Y|\le (2048H^5)^4 n.
$$

There is a map from $C$ into $[4|D|]$ that reflects equalities of two sums. Put $b_0=\lfloor p/(4|D|)\rfloor+1$. Choose $u$ modulo $p$ so that $uz$ has least nonnegative residue at least $2b_0$ for every nonzero $z\in D$. Such $u$ exists because $2b_0|D|<p$, and each nonzero $z$ excludes at most $2b_0$ choices. Map $x$ to the least residue of $ux$ divided by $b_0$, rounded down. Equal sums of two images imply that the corresponding sums of least residues differ by less than $2b_0$. Choose the orientation making that difference nonnegative. By construction the original sums agree modulo $p$, hence in the integers.

The map is injective and its image is $k$-free. Consecutive triples of any progression lift to midpoint equalities. The lifts would form a nonconstant progression, possibly in reverse order. One block of $n$ consecutive integers contains at least $|C|/(\lfloor 4|D|/n\rfloor+1)$ images. Translating the block proves $n\le L(H)r$.

If $u=F-1>0$, choose an extremal $A$ and $H=\lfloor n^2/u\rfloor+1$. Then $Hu\le2n^2$ and $L(H)\le L(1)H^{21}$. This proves the upper comparison, including the trivial case $u=0$. Szemerédi's theorem gives $r/n\to0$ for fixed $k$, proving $F=o(n^2)$ uniformly in $s\ge3$.

Lean files include [Paths](Lengths/Paths.lean), [Projection](Lengths/Projection.lean), [Interval](Lengths/Interval.lean) and [Extremal](Lengths/Extremal.lean).

## 2. Lower comparison

Let $n\ge s$ and $m\ge1$. Define

$$
U_m=(2\cdot 2^{m+2})^m(2^m(m+3))^{m+2},\qquad
V_s=(2s)^s(s+1)^s.
$$

Then

$$
n^{2m} r^{(m+2)(s-2)}
< V_s^m U_m^{s-2} n^{(m+2)(s-2)} F^m .
$$

In particular the lower constant in the [comparison](README.md#quantitative-comparison) is $1/(V_s U_m^{(s-2)/m})$. The bound on $F$ is exact as stated. For the maximum count $F-1$, use $F-1\ge F/2$ here. Indeed $[s]$ is $k$-free and contains one $s$-term progression, and padding preserves it.

**A product.** If $B\subseteq [b]$ and each $P_j$, $j\in B$, is a set of nonnegative integers, consider the union of $j+2bP_j$ over $j\in B$. Whenever $B$ and all the $P_j$ are $k$-free, so is the union. Midpoint equalities in the union give midpoint equalities separately in both coordinates because the low digits cannot carry. Thus the low digits of any $k$-term progression form a progression in $B$ and must be constant. The high parts would then form a nonconstant progression in one $P_j$.

Let $d$ be the least positive integer with $r d^m\ge(m+3)n$. Then $r d^m\le2^m(m+3)n$ by minimality, since $d\le2(d-1)$ for $d\ge2$. Among vectors in $[d]^{m+2}$ choose a largest class of equal squared Euclidean norm. There are at most $(m+2)(d-1)^2+1\le(m+3)d^2$ classes. Encode the chosen vectors as base-$2d$ integers. Their set $P$ has at least $d^m/(m+3)$ elements and no three-term progression. There are no carries in a midpoint equality, and the midpoint of two distinct points on a sphere has smaller squared norm.

Use an extremal set of size $r$ in $[n]$ as the low digits and take every high set equal to $P$. The result has at least $n$ elements and is $k$-free in an interval of length $M=2n(2d)^{m+2}$. In particular

$$
M^m r^{m+2}=(2\cdot 2^{m+2})^m n^m (r d^m)^{m+2}
\le U_m n^m n^{m+2}.
$$

**Translations.** Choose $S$ of size $\lfloor n/s\rfloor$ in this set. Use low digits $j\in[s]$ and high sets $u_j+S$ for a vector of nonnegative shifts $u$. This gives a $k$-free set of at most $n$ integers.

For each $x,y\in[M]$ and $(z_0,\ldots,z_{s-1})\in S^s$, set $u_j=M+x+jy-z_j$. All shifts are in $[(s+1)M]$. The resulting progression has terms

$$
j+2s(M+x+jy),\qquad j=0,\ldots,s-1.
$$

For fixed shifts, the first two terms recover $x,y$ and hence every $z_j$. So each vector of shifts corresponds to fewer than $F$ inputs. Counting all inputs gives

$$
M^2 |S|^s < ((s+1)M)^s F,\qquad
n^s < V_s M^{s-2} F
$$

since $n\le 2s|S|$. Raise the latter inequality to power $m$, multiply by $r^{(m+2)(s-2)}$, substitute the bound on $M^m r^{m+2}$ and cancel $n^{m(s-2)}$. The asserted comparison follows.

The product and translation steps build on [Fox and Pohoata, pp. 5–6](https://arxiv.org/pdf/1908.09905v2#page=5). The extra choice here is the factor of dimension $m+2$, sized to increase the original extremal set to at least $n$ points. It gives the exponent $1+2/m$ in place of $2$ in the interval-length loss.

Lean files include [Stack](Lengths/Stack.lean), [Amplify](Lengths/Amplify.lean), [Translates](Lengths/Translates.lean) and [Comparison](Lengths/Comparison.lean).

## 3. An estimate uniform in the lengths

Now $2\le s<k$. For positive integers $a,d$ with $s(sd)^a\le n$, we have

$$
d^{2a} < (a(d-1)^2+1)^3 F.
$$

Color each ordered pair of vectors $x,y\in[d]^a$ by the triple $(x\cdot x,x\cdot y,y\cdot y)$. Within a color class the squared norm of $x+jy$ is fixed for each $j$. In layer $j\in[s]$ use all vectors of that squared norm in $[sd]^a$. With $b=2sd$ and $\operatorname{enc}$ denoting base-$b$ encoding, send each vector $v$ in layer $j$ to $j+b\operatorname{enc}(v)$.

Every layer is three-term-free by the sphere argument. The low digit is $k$-free since $s<k$. The same no-carry argument as above shows that the set is $k$-free. Its size is at most $s(sd)^a$. Each pair of the chosen color gives an $s$-term progression with start $b\operatorname{enc}(x)$ and difference $1+b\operatorname{enc}(y)$. These data recover the pair. The number of colors is at most $(a(d-1)^2+1)^3$, proving the inequality.

Fix a positive integer $m$ and set $a=m+3$. Choose the largest $d$ with $s(sd)^a\le n$, taking $d=1$ if there is no positive choice. Then $n\le s(2sd)^a$ and $d^{2m}\le(m+4)^3 F$, the latter being automatic in the exceptional case. Thus

$$
n^{2m}\le (2^{m+3})^{2m}((m+4)^3)^{m+3}s^{2m(m+4)}F^{m+3}.
$$

If $\log s/\log n\to0$, taking logarithms and dividing by $\log n$ gives a lower limit of at least $2m/(m+3)$ for $\log F/\log n$. Let $m$ increase. The upper limit is at most two by the pair count. The argument imposes no further condition on $k$.

Lean files include [Digits](Lengths/Digits.lean), [Moments](Lengths/Moments.lean) and [Scale](Lengths/Scale.lean).

## 4. The two questions

With $s=3,k=4$ the first estimate and Szemerédi's theorem give $F(3,4,n)=o(n^2)$. For each fixed $k>3$ the last estimate gives $\log F(3,k,n)/\log n\to2$. [The joint theorem](Lengths.lean#L83-L89) proves both answers.
