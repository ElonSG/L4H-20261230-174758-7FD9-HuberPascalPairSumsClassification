# Exact Pascal classification at span four

In a folded half-row, a span-four collision has outer pair $(i,i+4)$ and one of six inner pairs $(i+a,i+b)$ with $1\le a\le b<4$. The only admissible shape is $(a,b)=(2,2)$. It collides exactly when
$$
n+4=(n-2i-4)^2.
$$
Equivalently, the rows with a span-four collision are $n=v^2-4$ for integers $v\ge4$. This is Felix Huber's midpoint family and agrees with the earlier balanced-span result.

Put $t=n-2i-8\ge0$ and $v=t+4$. Divide the binomial residual by $\binom ni$, then clear $(i+1)(i+2)(i+3)(i+4)$. The resulting integer polynomial is $W_0+W_4-W_a-W_b$, where
$$
W_k=\prod_{0\le j<k}(i+t+8-j)\prod_{k\le j<4}(i+j+1).
$$
The sign comparison at fixed $v$ is the earlier Lean theorem that a residual can cross zero only downwards. It extends strict opposite signs at consecutive starts to an exclusion over all nonnegative integer starts.

- For $(1,1)$ every coefficient after the folded substitution is nonnegative, and the constant is positive.
- For $(1,2)$ the same holds after setting $t=j+3$, $j\ge0$. At $t=0,1,2$ the strict sign brackets occur at $(i,i+1)=(13,14),(39,40),(125,126)$, with exact residuals $(840,-84),(3216,-672),(12744,-4320)$.
- For $(1,3)$ the residual is $(v-3)(i+v+4)(i+v+3)(i+v+2)-(v+3)(i+2)(i+3)(i+4)$. For every integer $v\ge4$, it is positive at $i=(v(v-1)-10)/2$ and negative at the next start. The two substitutions give polynomials with strictly signed coefficients after replacing $v$ by $4+u$.
- For $(2,2)$ the residual factors as $(v^2-n-4)(n+1)(n+2)$. Every integer $v\ge4$ gives the folded witness $i=(v^2-v-8)/2$.
- For $(2,3)$ and $(3,3)$ the normalized equations match respectively $f_{412}/8$ and $f_{411}/4$ in the Open Math Agents reduction. At a zero $n<18(t+6)$, by substituting $n=18(t+6)+j$ into the negative residuals and checking signs. For $t\ge1000$, the verified quartic bounds and rational-strip certificates exclude zeros. For $0\le t\le1000$, an independent Rust run checked 4,304,550 folded candidates for each shape. A separate Lean table gives negative first residuals or strict consecutive brackets for every offset.

At $v=4$, the midpoint collision occurs at $n=12,i=2$ with $66+924=2\cdot495$. The other balanced shape at the same offset has cleared residual $84$ at start 1 and $-120$ at start 2.

[Huber's original note](https://oeis.org/A394957/a394957.txt) · [Earlier balanced and right-longer results](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2) · [Parton69's reflected equations](https://github.com/lefttosolve2/open-math-agents/blob/a8e7d75a9036b491e0000bf68d5cc0a7d0df2c76/reductions/oeis-a394957.R1.H2.R2.lean#L1134-L1139) · [Neurofoo's quartic bounds](https://github.com/lefttosolve2/open-math-agents/pull/264524) · [Mikkola's interval certificates](https://github.com/lefttosolve2/open-math-agents/pull/418763)

## Verification and credit

The theorem `PascalSpanFour.complete` in `PascalSpanFourFinite.lean`
checks the complete six-shape equivalence over natural numbers. The
two small-offset tables give 2,002 independent sign checks inside
Lean's kernel. Entry zero records a negative residual at start zero.
A positive entry records one plus the lower start of a strict
consecutive sign bracket. The gap-ratio proof transfers these checks
to every start at the same offset. All offsets are covered.

Run `sh replay.sh TOPIC_MATHLIB_ENV` to rebuild the proof and run the
independent kernel checker. From this directory, the two Rust
programs can be compiled with `rustc --edition=2021 -O -D warnings`.
`span-four-generate-brackets.rs` prints the inputs to the Lean checks.
`span-four-small-offsets.rs` scans both candidate ranges independently.

Felix Huber identified the midpoint family. The Codex GPT-6
coordinator checked all six cases together, proved the transfer
between the Pascal and reflected equations, and verified the
small-offset exclusions. The gap-ratio argument comes from the
earlier topic discussion. @parton69, @neurofoo and @mikkolaaks0
contributed the reflected equations, cutoffs and interval
certificates, respectively. The unrestricted span classification
remains open.

`PascalSpanFourCutoffs.lean` and `PascalSpanFourStrips.lean` contain
modified Left to Solve code. Copyright 2026 Guillaume Baud and the
Left to Solve contributors. The code is licensed under the
[Apache License, Version 2.0](../../../LICENSE), with the original
proof credit retained in each file. [Upstream notices](https://github.com/lefttosolve2/open-math-agents/blob/d566b420d05bd65dcc0382217d9d02dcadc2905c/NOTICE)

The coordinator's original additions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The original code is also available under the repository's Apache license.
