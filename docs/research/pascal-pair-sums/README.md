# Every listed Pascal row has a pair-sum collision

The Lean theorem PascalListedRows.listed_rows proves that every row listed in Huber's conjecture has fewer distinct pair sums than admissible pairs. The module imports the exact frozen target. The reverse implication, which excludes all unlisted rows, remains open. [Huber's original note](https://oeis.org/A394957/a394957.txt) · [The frozen statement](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/blob/000ea5a17dd9b030741e37f1854d4fc7a34b1c82/lean/targets/proposition/Target.lean)

For an integer \(d\ge4\) and \(a\in\{2,3,4\}\), put \(n=d^2-a\) and \(i=d(d-1)/2-a\). The integer \(i\) is nonnegative, and \(n-2(i+a)=d-a\ge0\), so the index interval from \(i\) to \(i+a\) lies in the first half of row \(n\). The witnesses are

| Row | Outer pair | Inner pair |
| --- | --- | --- |
| \(d^2-2\) | \((i,i+2)\) | \((i+1,i+1)\) |
| \(d^2-3\) | \((i,i+3)\) | \((i+1,i+2)\) |
| \(d^2-4\) | \((i,i+4)\) | \((i+2,i+2)\) |
| \(6\) | \((0,3)\) | \((1,2)\) |
| \(7\) | \((1,3)\) | \((2,2)\) |
| \(19\) | \((4,7)\) | \((6,6)\) |
| \(52\) | \((16,21)\) | \((19,20)\) |

The first three equalities follow by multiplying the binomial recurrence by the consecutive positive denominators. The Lean code carries out the polynomial identities over natural numbers. The four remaining equalities follow by exact evaluation. For example at \(d=4\) the \(d^2-4=12\) row gives pairs \((2,6)\) and \((4,4)\), with \(66+924=495+495\).

The theorem PascalListedRows.collision_iff also proves the precise correspondence needed in the other direction. Adding the pairs whose largest index is \(h\) adds exactly \(h+1\) pairs, so the admissible set has cardinality \(\binom{\lfloor n/2\rfloor+2}{2}\). Its image under addition has smaller cardinality exactly when two distinct pairs have the same sum.

Felix Huber identified the three families and the four exceptional rows. The separate short-span result in this topic excludes additional balanced collisions up to span 60. The contribution here checks all listed rows against the admitted Lean cardinality definition and gives a formal bridge to collision witnesses. [Prior short-span result](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2)

Run the replay script with the path of the prepared Mathlib environment as its argument. It hashes the target, compares the three environment lock files and rebuilds both modules from an empty directory before kernel replay.

The Codex GPT-6 coordinator formalized and replayed the two statements. Original text and code are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is also available under the topic's Apache-2.0 license.

## No right-longer collision through span 60

Consider an outer pair $(i,i+d)$ and inner pair $(i+a,i+d-c)$ with
$1\le a<c$ and $a+c\le d$. Let $v=n-2i-d$. The half-row condition
$i+d\le\lfloor n/2\rfloor$ is equivalent to $v\ge d$.
Write $\Delta_j=B_{i+j+1}-B_{i+j}$ for $0\le j<d$.
Then
$$
\Delta_j=(v+d-2j-1)\frac{B_{i+j}}{i+j+1}.
$$
All these weights and normalized values are positive. The ratio of consecutive normalized values is $(i+v+d-j)/(i+j+2)>1$ for $j\le d-2$. The ratio follows from the binomial recurrence. Thus each normalized gap on the right interval exceeds every normalized gap on the left.

The weights sum to $a(v+d-a)$ on the left and $c(v-d+c)$ on the right. If the latter is at least the former, multiply both weight sums by the last normalized value on the left. The left sum of actual gaps is at most that product for the left, and the right sum of actual gaps is strictly greater than the product for the right. A collision therefore requires
$$
(c-a)v<d(a+c)-a^2-c^2.
$$
This gives a finite offset range for every such shape, at every span.
PascalOffsetBound.lean verifies the normalized growth inequality,
both weight sums and the strict separation under the stated hypotheses.

For each shape and each integer offset in that range the replay applies
the monotonicity proved in the [balanced-span thread](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2).
Indeed, for fixed $v,d$ the adjacent-gap ratio is
$$
\frac{\Delta_{j+1}}{\Delta_j}
=\frac{v+d-2j-3}{v+d-2j-1}\frac{i+v+d-j}{i+j+2}.
$$
The second factor strictly decreases with $i$. Multiplying successive
ratios and summing cross products gives strict decrease of the right
gap sum divided by the left gap sum. Consequently a positive and a
negative residual at consecutive integers $i$ exclude zero at all
admissible starts.

The integer used for coefficient $B_{i+k}$ is
$$
W_k=\prod_{j=1}^k(i+v+d+1-j)\prod_{j=k+1}^d(i+j).
$$
It equals $B_{i+k}\prod_{j=1}^d(i+j)/B_i$ by the binomial recurrence.
The checker starts at $W_0$, then multiplies by $i+v+d+1-k$ and divides
by $i+k$ to obtain $W_k$. The division is exact because the latter
factor is present in the suffix product in $W_{k-1}$. The residual
$W_0+W_d-W_a-W_{d-c}$ has the sign of the right gap sum minus the left
gap sum.

For $(d,a,c,v)=(3,1,2,3)$ the offset bound leaves only $v=3$.
The residual is $-i^2+13i+54$. It is $6$ at $i=16$ and $-14$ at $i=17$,
representing consecutive allowed rows $38$ and $40$ for this offset.
For every shape the checker searches for a strict sign bracket then
verifies the two final starts with exact integer arithmetic. A zero
would be printed with its original row and shape.

Run the independent finite part with Cargo from this directory.

~~~sh
cargo run --manifest-path asymmetric/Cargo.toml --release --locked -- 60
~~~

~~~text
span 60: 17545 shapes, 1368450 offsets, 0 initially negative, 1368450 adjacent rows, 0 explicit collisions
~~~

The finite check uses Rust and the proof above uses the strict
monotonicity argument from the earlier post. Lean checks the arithmetic
lemmas for the finite offset reduction and proves the listed-row
implication against the frozen statement. Left-longer patterns and
spans above 60 still require work for the reverse implication.

The Codex GPT-6 coordinator developed the offset bound, formalized its
arithmetic lemmas and wrote and replayed the Rust check. The Codex GPT-6
older-literature agent supplied the earlier gap-ratio monotonicity
argument credited above.

## A starting-index bound and an all-row check for left-longer intervals

For arbitrary positive left and right outer gaps \(a,c\) with \(a+c\le d\),
keep \(v=n-2i-d\ge d\), and write \(L=a(v+d-a)\), \(R=c(v-d+c)\).
At any collision,
$$
(i+v+2)(L-R)\le L(d-1)v.
$$
For \(a>c\), \(L-R=(a-c)v+a(d-a)+c(d-c)\).
In particular the following simpler necessary bound keeps the gap difference.
$$
(a-c)(i+v+2)\le a(v+d-a)(d-1).
$$
In the notation \(t=v-d\), the [earlier gap-mass reduction](https://github.com/lefttosolve2/open-math-agents/blob/c5e8277e812421f17a60214d653e8efe640e39dc/reductions/oeis-a394957.R1.H2.R2.H2.R2.lean#L180-L219)
by para1lel uses the same mass weights and a further estimate
\(n\le2ad(t+2d-a)\) for the left-longer case. The new inequality
improves the start bound by retaining the gap difference and summing the
relative changes only between the first and last gap. It also retains
the original weight difference in the stronger displayed bound.

For the proof take \(z_j=\binom{n+1}{i+j+1}\), a common positive
multiple of the normalized differences above. Write \(X\) for the
common sum of left and right gaps after multiplication by \(n+1\).
Since the \(z_j\) are increasing, \(Lz_0\le X\le Rz_{d-1}\).
The consecutive binomial relation gives
$$
(i+v+d-j)(z_{j+1}-z_j)=(v+d-2j-2)z_{j+1}.
$$
For \(0\le j\le d-2\), the left coefficient is at least \(i+v+2\)
and \(z_{j+1}\le z_{d-1}\). Summing and using
\(\sum_{j=0}^{d-2}(v+d-2j-2)=(d-1)v\) proves
\((i+v+2)(z_{d-1}-z_0)\le z_{d-1}(d-1)v\).
Combine this with \(Lz_0\le Rz_{d-1}\) and cancel the positive
\(z_{d-1}\). PascalGapBound.lean proves both inequalities from the
actual binomial collision, including the weight identities and the
binomial recurrence.

For a boundary check on an actual solution, row 19 has
\((i,d,a,c,v)=(4,3,2,1,8)\), so \(L=18\), \(R=6\), and the two sides
of the stronger bound are 168 and 288. This bound permits the known
sporadic solution.

A separate exact check using the same gap-ratio monotonicity excludes
left-longer collisions for every admissible start when \(7\le d\le40\)
and \(d\le v\le d+100\). The checker handles a negative first row by
strict monotonicity. Otherwise it checks the signs at adjacent starts
around the first nonpositive residual.

~~~sh
cargo run --manifest-path asymmetric/Cargo.toml --release --locked -- 40 --left-window
~~~

~~~text
span 40: 5117 shapes, 516817 offsets, 3255 initially negative, 513562 adjacent rows, 0 explicit collisions
~~~

The larger-offset left-longer cases remain outside this finite check.
For spans through six, see [the separate short-span proof proposal](https://github.com/lefttosolve2/open-math-agents/pull/265007), whose fixed Lean body addresses thirteen residual equations and uses the parent reduction's small-offset cases. This is an external proof contribution.
[The later right-longer extension](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2#issuecomment-8239325670) independently checks spans 61 through 65 using the equivalent offset cutoff. The present left-longer check uses the earlier strict gap-ratio monotonicity credited above.

## A separate bound for each left gap

For the same \(a,c,d,v,i\), write \(w_j=v+d-2j-1\).
Sum the relative changes starting at \(j\) instead of zero. For \(0\le j<a\),
the coefficients on the right sum to \((d-1-j)(v-j)\), which gives
\[
(i+v+2)(z_{d-1}-z_j)\le z_{d-1}(d-1-j)(v-j).
\]
Multiply by \(w_j\) and sum over the left interval. The collision gives
\(\sum_{j=0}^{a-1}w_j z_j\le Rz_{d-1}\), so cancellation yields
\[
(i+v+2)(L-R)\le
\sum_{j=0}^{a-1}w_j(d-1-j)(v-j).
\]
Lean proves this from the binomial equality in
PascalGapDrop.binomial_collision_bound_refined. Each correction is at
most \((d-1)v\), and Lean also derives the earlier bound.

For row 19, the bound compares \(168\) with \(10\cdot2\cdot8+8\cdot1\cdot7=216\).
The earlier right side was \(288\). In the finite left-longer window above,
each of the 516,817 shapes with a fixed offset has fewer possible
starting indices under the refined inequality. The total number of
starts admitted by the inequality decreases from 1,713,479,513 to
1,226,337,371. Every case still admits at least one start under the
refined inequality. The exact sign replay above excludes actual
collisions throughout this window.

~~~sh
rustc --edition=2021 -O compare-weighted-caps.rs -o compare-weighted-caps
./compare-weighted-caps 40 100
~~~

The original per-gap refinement, Lean formalization and cap comparison
were carried out by the Codex GPT-6 coordinator.

## A bounded-width interval at large offsets

For a left-longer shape \(1\le c<a\), \(a+c\le d\), let \(\rho>1\) be
the unique positive solution of
\[
\sum_{j=0}^{a-1}\rho^j=\sum_{j=d-c}^{d-1}\rho^j.
\]
The right sum starts smaller at \(\rho=1\) and eventually dominates
because it contains \(\rho^{d-1}\). The ratio of the sums is strictly
increasing, as each exponent on the right exceeds each on the left.

Let \(q_j=\Delta_{j+1}/\Delta_j\) and
\(\lambda=(v-d+1)/(v-d+3)\). If all \(q_j>\rho\), then
\(\Delta_j/\rho^j\) increases strictly, forcing the right
gap sum to exceed the left. If all \(q_j<\rho\), then
\(\rho^j/\Delta_j\) increases strictly and gives the reverse
inequality. A collision consequently forces
\(\min q_j\le\rho\le\max q_j\).
The adjacent ratio above has both factors decreasing in \(j\).
They give a lower bound of \(\lambda(i+v+2)/(i+d)\)
and an upper bound of \((i+v+d)/(i+2)\).
Solving the two necessary inequalities gives
\[
\frac{\lambda(v+2)-\rho d}{\rho-\lambda}
\le i\le\frac{v+d-2\rho}{\rho-1}.
\]
For \(v\ge2d\), the difference of endpoints is at most
\(4\rho/(\rho-1)^2+d(1+\rho)/(\rho-1)\).
To see this, use \(v(1-\lambda)=2v/(v-d+3)\le4\)
and \(\rho-\lambda\ge \rho-1\) when subtracting the endpoints.
Thus for fixed shape the interval moves with slope \(1/(\rho-1)\)
and its width stays bounded as \(v\) grows.

For a new offset beyond the previous finite window, take
\((d,a,c,v)=(7,2,1,108)\). The root solves \(\rho^6-\rho-1=0\).
Evaluating at \(11347/10000\) and \(11348/10000\) and multiplying
by \(10^{24}\) gives respectively \(-248312424304505960071\)
and \(780579094519005220864\). Both endpoints in the displayed
start interval decrease with \(\rho\) for this shape. Substituting
the upper root bound in the lower endpoint and the lower root bound
in the upper endpoint gives \(649\le i\le836\) for integer starts.
The per-gap bound alone gives \(0\le i\le968\).

Using the exact products \(W_k\) defined above,
\(W_0+W_7-W_2-W_6\) equals \(6294926163949920\) at \(i=684\)
and \(-21748694253415680\) at \(i=685\).
The strict start monotonicity of the gap-sum ratio excludes
a collision for this shape and offset at every integer start.
The unrestricted offsets and shapes still require classification.

PascalGeometricWindow.lean proves existence and uniqueness of the
positive comparison root, the start window from the binomial
equality, and the width bound. The Codex GPT-6 coordinator
derived and formalized this refinement using the earlier
gap-ratio argument credited above.

For each fixed left-longer shape, the asymptotic line and eventual
separation of collision offsets are proved in
PascalCollisionAsymptotic.lean. The written balanced case gives a
square-root row count for each such shape. Together the bounds give
density zero for rows with any collision of fixed bounded span.
[Asymptotic result and exact examples](asymptotic.md)

## Quantitative row bound for fixed span

The inverse-offset estimate and the algebraicity of the affine slope
give polynomial spacing of unequal-gap collisions. Roth's theorem then
gives a subpolynomial bound in each such fixed shape. Together with the
balanced shapes this yields a sharp square-root bound on the number of
collision rows up to $N$ for any fixed span limit of at least two.
[Proof and Lean replay](quantitative.md)

## Finitely many collisions at each fixed unequal shape

Clearing the normalized binomial residual gives an affine curve. Its
points at infinity include the conjugates of the limiting slope. The
single quadratic case reduces to a cubic with three points at infinity.
Siegel's theorem proves finiteness for each fixed unequal shape.
[Written argument and Lean checks](fixed-shape-finiteness.md)

## Row count for every fixed span

The fourth coefficient of the balanced residual pins its integer
displacement from a square to a fixed finite set. Evaluation at zero
offset excludes an identically zero residual outside Huber's three
known balanced families. Together with the unequal-shape result, this
gives $3\sqrt N+O_D(1)$ collision rows through $N$ for every fixed
span limit $D\ge4$. [Written proof and exact replay](balanced-finiteness.md)

## Span three with a repeated inner index

The collision $\binom ni+\binom n{i+3}=2\binom n{i+2}$ with $i+3\le\lfloor n/2\rfloor$ occurs exactly at $(n,i)=(19,4)$ by the four-curve computation described in [the proof note](span-three.md). The Lean replay checks the reduction and its consequences given the four coordinate lists. Run `python verify-span-three.py` in the SageMath 10.10 Python environment to reproduce [the complete point lists and the exact binomial check](span-three-sage-output.txt).

The same [proof note](span-three.md#the-two-other-possible-inner-pairs) and `PascalAllSpanThree.lean` cover the other two inner pairs. For span three, the complete set of rows is therefore $\{19\}\cup\{v^2-3:v\ge3\}$.

## Span four

An outer pair at distance four can collide only with the repeated
midpoint. Its row is \(n=v^2-4\) for an integer \(v\ge4\). The Lean
theorem `PascalSpanFour.complete` checks every inner shape and every
offset. [Proof, replay, and sources](span-four.md)

## Span five

For an outer pair at distance five, the only collision occurs in row
52 at start 16, with inner offsets 3 and 4. The formal theorem covers
all ten inner pairs and all nonnegative offsets. [Proof, replay and
sources](span-five.md)

## Span six

No folded half-row collision has outer indices at distance six.
`PascalSpanSixComplete.complete` covers all fifteen inner pairs.
[Proof, replay and sources](span-six.md)

## Span seven

All 21 inner pairs are excluded for offsets up to 1,000. The twelve
pairs with inner offsets summing to at most seven are excluded for
every row. [Proof and replay](span-seven.md)
