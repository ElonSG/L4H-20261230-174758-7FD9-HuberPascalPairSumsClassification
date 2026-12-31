# Finiteness for each fixed unequal Pascal collision shape

Fix positive integers $a,c,d$ with $a+c\le d$ and $a\ne c$. In the
folded half-row, consider collisions with indices $(i,i+a,i+d-c,i+d)$
and let $v=n-2i-d\ge d$. There are only finitely many such collisions
for this fixed shape. In particular, for any fixed span bound, all
sufficiently large collision rows within that bound have a balanced
shape. The argument uses Siegel's theorem and gives no explicit
largest row.

Write $b=d-c$. For $a<c$, the earlier gap-mass bound already leaves
only finitely many offsets and at most one start per offset. Suppose
$a>c$ henceforth. With the notation of the earlier normalized
coefficient product, clear its denominator to get the integer
polynomial
$$
 H(X,Y)=W_0+W_d-W_a-W_b,\qquad
 W_k=\prod_{j=0}^{k-1}(X+Y+d-j)\prod_{j=k}^{d-1}(X+j+1).
$$
Its integral zeros at $(X,Y)=(i,v)$ include every collision in the
fixed shape. The polynomial's homogeneous degree-$d$ part is
$$
 H_d(X,Y)=X^d+(X+Y)^d-(X+Y)^aX^{d-a}-(X+Y)^bX^{d-b}.
$$
For $\rho>1$ the geometric comparison root and $P(r)=1+r^d-r^a-r^b$,
the earlier proof gives $P'(\rho)>0$ and $i/v\to\alpha=1/(\rho-1)$
along any sequence of collision offsets tending to infinity.
Since $H_d(s,1)=s^dP((s+1)/s)$, the derivative of $H_d(s,1)$ at
$\alpha$ is $-\alpha^{d-2}P'(\rho)\ne0$. The point
$[\alpha:1:0]$ in the projective plane is therefore smooth on the
projective curve given by homogenizing $H$.
[Earlier asymptotic result](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2#issuecomment-8242446997)

## The component containing an unbounded sequence

Assume infinitely many collisions of this fixed shape. The strict
comparison in the earlier proof gives at most one $i$ for each $v$,
so some irreducible factor $F$ of $H$ over $\mathbb Q$ contains an
infinite sequence of integer points with $v$ tending to infinity.
If $F$ split into several factors over $\overline{\mathbb Q}$, the
Galois group of a finite splitting field of these factors would act
transitively on its distinct irreducible components. Every rational
point on one of them would then be on all of them. Two distinct
irreducible plane curves have finitely many intersection points, so
$F$ is geometrically irreducible.

The limit $[i/v:1:1/v]\to[\alpha:1:0]$ belongs to the projective
closure of $F=0$. All its conjugates belong to that same closure
because $F$ has rational coefficients. They are distinct smooth
points at infinity and remain distinct after normalization.
The degrees $[\mathbb Q(\alpha):\mathbb Q]$ and
$[\mathbb Q(\rho):\mathbb Q]$ are equal. If this common degree is at
least three, Siegel's theorem makes the integral points on the
affine component finite, contradicting the infinite sequence.
[A. Levin, Theorem 2.1A, p. 610](https://annals.math.princeton.edu/wp-content/uploads/annals-v170-n2-p04-p.pdf#page=4)

## The only quadratic slope

The monic integral $P$ has constant term one, so $\rho>1$ is
irrational. Its geometric comparison is
$$
 \sum_{j=0}^{a-1}\rho^j=\sum_{j=b}^{d-1}\rho^j .
$$
For $r\ge2$ the left sum is $(r^a-1)/(r-1)<r^a$, whereas the right
sum is at least $r^b\ge r^a$. For $0<r<1$ every left summand is
strictly greater than every right summand, and the left side has
more terms. In particular $1<\rho<2$, and $P$ has no root in $(0,1)$.

Suppose $\rho$ is quadratic. Its monic minimal polynomial over
$\mathbb Q$ is integral by Gauss's lemma and has constant term
$\pm1$ because it divides $P$ in $\mathbb Z[X]$. Constant term $+1$
would make $1/\rho$ a conjugate root of $P$ in $(0,1)$. Thus the
other root is $-1/\rho$, and the integral trace $\rho-1/\rho$ lies
strictly between 0 and 2. The trace is 1, so $\rho$ is the positive
root of $r^2-r-1=0$.

At this root the left sum is $\rho^{a+1}-\rho$. If $c\ge2$, the
right sum is at least $\rho^a+\rho^{a+1}$, too large. Thus $c=1$.
For $a>2$, the left sum is strictly between $\rho^a$ and
$\rho^{a+1}$, since $\rho^{a+1}-\rho^a=\rho^{a-1}>\rho$.
It cannot equal the single right power. For $a=2$ the left sum
equals $\rho^2$, and hence $b=2$ and $d=3$.

## The cubic of shape $(d,a,c)=(3,2,1)$

With $x=i+2$ and $y=i+v+2$, the cleared residual is
$$
 J(x,y)=x^3-x+y^3-y-2y(y+1)(x+1).
$$
Its degree-three part is $(x-y)(x^2+xy-y^2)$, whose three factors
over the algebraic closure are distinct. To factor $J$ over
$\mathbb Q$ would require a rational linear factor because $J$ has
degree three. Its leading linear term must be proportional to
$x-y$, since $x^2+xy-y^2$ is irreducible over $\mathbb Q$. Thus a
rational linear factor would give $J(x,x+u)=0$ identically for
some rational $u$. The coefficient of $x^2$ is $-u-4$, which
forces $u=-4$. At $u=-4$ the coefficient of $x$ is $36$, so no
linear factor exists. The cubic is irreducible over $\mathbb Q$.
If it had infinitely many integral points it would be geometrically
irreducible by the same component argument. Its projective closure
has three distinct smooth points at infinity, and Siegel's theorem
again contradicts infinitude.

For the type $(2,0,1)$ example in Huber's note, $n=19$ and $i=4$
give $v=8$, $x=6$, $y=14$, and $J(6,14)=0$. The nearby admissible
row $n=18$ with the same start gives $v=7$ and $J(6,13)=-154$.
The argument gives finiteness for the type and does not determine its
complete list of integral points.
[F. Huber, source note, sporadic local type $(2,0,1)$](https://oeis.org/A394957/a394957.txt)

The combination with the right-longer offset bound establishes the
claim for all fixed unequal shapes. Neither this theorem nor Siegel's
theorem gives a bound uniform in the span.

## Consequence through span 60

The earlier balanced classification through span 60 leaves only the
three square-neighbor families. With the unequal-shape finiteness result,
the rows admitting a collision through span 60 therefore differ from
the union of those three families by a finite set. The three rows
associated with each sufficiently large square are distinct from those
associated with any other square. Consequently the number of rows up to
$N$ with a collision through span 60 is $3\sqrt N+O(1)$.
[Earlier balanced classification](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2)
## Verification
The accompanying Lean file proves the root bound, the shape restriction
when the comparison root satisfies the golden-ratio quadratic, the cubic
identities, and the exact residuals. The rational-factor argument and
the application of Siegel's theorem are in the written proof.
[Lean checks](PascalCollisionFiniteness.lean) · [Replay](replay.sh)

Original contributions in this supplement are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
