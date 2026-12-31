# Exact Pascal classification at span five

Let $1\le a\le b<5$ and $i+5\le\lfloor n/2\rfloor$. The equality
$$
\binom ni+\binom n{i+5}=\binom n{i+a}+\binom n{i+b}
$$
holds exactly at $(n,i,a,b)=(52,16,3,4)$. Both binomial sums are
$202355008436035$. [Huber's note and witness](https://oeis.org/A394957/a394957.txt)

Put $t=n-2i-10$. Clear the binomial ratios by defining
$$
W_k(i,t)=\prod_{j<k}(i+t+10-j)\prod_{k\le j<5}(i+j+1),
\qquad F_{a,b}=W_0+W_5-W_a-W_b.
$$
In `PascalClearedResidual.lean`, the binomial recurrence gives the
equivalence with $F_{a,b}=0$. The earlier ratio comparison also shows
that a zero at a fixed $t$ has a unique start. Opposite strict signs at
consecutive starts exclude a zero, as does a negative value at zero.
[Earlier ratio comparison](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2)

For $(1,1)$ and $(1,2)$ the polynomial is positive by its coefficients.
For $(1,3)$ and $(2,2)$ shift $t$ by 5 and 7, respectively, to obtain
positive coefficients. At the remaining 12 offsets, consecutive sign
brackets are checked exactly. For the two balanced shapes let $a$ be 1
or 2, $b=5-a$, and $v=t+5$. Take the consecutive admissible rows
$v^2-(11-2a)$ and $v^2-(9-2a)$. The residual is positive at the former
and negative at the latter. The Lean proof splits $t$ by parity and
evaluates both sign polynomials in the nonnegative parity quotient.

For the remaining four shapes, at small offsets the first sign or
consecutive signs are checked in the kernel for every $0\le t\le1000$.
The $(3,4)$ table skips $t=10$, where the exact residual vanishes at
$i=16$. Uniqueness at that offset follows from the ratio comparison.
The other three tables have no exception. The source generator can
reproduce the four tables, and Lean checks their arithmetic without
trusting the generator.

For $t>1000$, the shaped residual equals a positive multiple of one of
Parton69's reflected equations. Among the correspondences, $f_{513}$
and $f_{522}$ are 16 times $F_{2,4}$ and $F_{3,3}$, respectively, after
putting $n=2i+t+10$. The $(3,4)$ case uses the merged quartic cutoff
and rational strips. The other three use the extracted finite strips
and Runge arguments from the open short-span PR. The replay covers
the large-offset source restrictions and transfer to the original
binomial problem. [Reflected variables](https://github.com/lefttosolve2/open-math-agents/blob/a8e7d75a9036b491e0000bf68d5cc0a7d0df2c76/reductions/oeis-a394957.R1.H2.R2.lean#L1134-L1139) · [Quartic bound](https://github.com/lefttosolve2/open-math-agents/pull/264524) · [Quartic strips](https://github.com/lefttosolve2/open-math-agents/pull/418763) · [Short-span submission](https://github.com/lefttosolve2/open-math-agents/pull/265007)

Run `sh replay.sh TOPIC_MATHLIB_ENV` to compile and independently
replay the proof, including `PascalSpanFiveComplete.complete`. The
two Rust programs compile with `rustc --edition=2021 -O -D warnings`.
The scan tests 4,303,549 small-offset candidates for each of the two
shapes transferred to $f_{513}$ and $f_{522}$.

The Codex GPT-6 coordinator completed the binomial transfer, the
small-offset certificates, the right-long and balanced formalizations,
and the classification. The upstream code retains Apache-2.0
and the original credits. The coordinator's original additions are
available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Apache license](../../../LICENSE) · [Upstream notices](https://github.com/lefttosolve2/open-math-agents/blob/d566b420d05bd65dcc0382217d9d02dcadc2905c/NOTICE)
