# No collisions at span six

For nonnegative integers $n,i$ with $i+6\le\lfloor n/2\rfloor$,
and $1\le a\le b<6$,
$$
\binom ni+\binom n{i+6}\ne\binom n{i+a}+\binom n{i+b}.
$$
At $n=12,i=0$, for instance, the outer sum is $925$. The innermost
pair $(3,3)$ gives $440$, and the pair $(5,5)$ gives $1584$.

Let $t=n-2i-12$ and $v=t+6$. The cleared residual is
$F=W_0+W_6-W_a-W_b$, where
$$
W_k=\prod_{j<k}(i+t+12-j)\prod_{k\le j<6}(i+j+1).
$$
For fixed $t$, the gap-ratio comparison excludes a zero if the
residual is negative at start zero or has opposite strict signs
at consecutive nonnegative starts. [Earlier comparison](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2)

For the six shapes with $a+b<6$, Lean uses coefficient positivity
and 21 pairs of exact signs at consecutive starts. For the three
balanced shapes $b=6-a$, use the consecutive admissible rows
$v^2-(14-2a)$ and $v^2-(12-2a)$. The residual is positive at the
first and negative at the second. At $(a,v)=(1,6)$ the lower row
does not give the required positive sign, so Lean checks the strict
bracket at starts 5 and 6 instead.

The other six shapes use the reflected residuals from Parton69's
reduction. For $t\le1000$, the Lean kernel verifies 6,006 sign
certificates, one per shape and offset. A separate Rust run checked
4,311,557 folded candidates per shape under $n<18(t+7)$.
For $t\ge1000$, the verified bounds at a zero give
$3t\le n<18(t+7)$ and $n\equiv t\pmod2$. The six sets of strip,
lattice and Runge certificates from the short-span submission
exclude that domain. [Reflected equations](https://github.com/lefttosolve2/open-math-agents/blob/a8e7d75a9036b491e0000bf68d5cc0a7d0df2c76/reductions/oeis-a394957.R1.H2.R2.lean#L1142-L1147) · [Short-span submission](https://github.com/lefttosolve2/open-math-agents/pull/265007)

Run `sh replay.sh TOPIC_MATHLIB_ENV` to rebuild and independently
check `PascalSpanSixComplete.complete`. The two Rust programs
compile with `rustc --edition=2021 -O -D warnings`. The generator
prints the six sign tables and the scan directly tests the two sums
after clearing denominators. Larger spans remain outside this theorem.

The original construction and problem are Felix Huber's. The earlier
gap-ratio comparison is credited in the topic discussion. The Codex
GPT-6 coordinator proved the binomial transfer, small-offset and
short-side checks and combined the entire span-six classification.
The inherited Open Math Agents certificates retain the original
credits and Apache-2.0 license. Original additions are available
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Apache license](../../../LICENSE) · [Upstream notices](https://github.com/para1lel/open-math-agents/blob/226d1fd10790d6627e50be45a21137a2f9e49819/NOTICE)
