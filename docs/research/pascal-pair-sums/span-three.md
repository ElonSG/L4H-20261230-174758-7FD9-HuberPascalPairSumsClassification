# The span-three collision with a repeated inner index

For nonnegative integers $n,i$ with $i+3\le\lfloor n/2\rfloor$, the equality
$$
\binom ni+\binom n{i+3}=2\binom n{i+2}
$$
holds exactly at $(n,i)=(19,4)$. The result uses Lean for the algebraic reductions and the finite exclusion of indices. It uses SageMath 10.10 for the completeness of four integral or $2$-integral point lists.

Put $t=n-2i-5\ge1$. Dividing by $\binom ni>0$ and clearing the consecutive positive denominators $(i+1)(i+2)(i+3)$ gives
$$
(t+6)i^2+(-t^2+6t+36)i-t^3-6t^2+7t+54=0.
$$
Completing the square shows that $tF(t)$ is a square for $F(t)=5t^3+36t^2+80t+48$. Write $t=su^2$ with $s$ squarefree and $u>0$. If $Y^2=tF(t)$, then $u\mid Y$ and $s\mid Y/u$. Thus $F(t)=sz^2$ for an integer $z$. Since $s$ divides both $t$ and $F(t)$, it divides $48$, leaving $s\in\{1,2,3,6\}$.

The four maps below send every such $(t,z)$ to the indicated rational model. In the first, second and fourth rows, $x$ is integral because $t=su^2$. In the third row $4x$ is integral, and the Sage enumeration covers the larger set where every denominator prime of $x$ is $2$.

| $s$ | $x$ | $y$ | Curve | Complete $x$ list | Positive $t$ with $t/s$ square |
|---|---|---|---|---|---|
| 1 | $5t+12$ | $5z$ | $y^2=x^3-32x-144$ | $17$ | $1$ |
| 2 | $(5t+12)/2$ | $5z/2$ | $y^2=x^3-8x-18$ | $11$ | $2$ |
| 3 | $3(5t+12)/4$ | $(45z-4)/8$ | $y^2+y=x^3-18x-61$ | $7,9,1161/4$ | $75$ |
| 6 | $3(5t+12)/2$ | $45z/2$ | $y^2=x^3-72x-486$ | $63$ | $6$ |

The rank-one bases are computed with `gens(proof=True,use_database=False,only_use_mwrank=True)`. The three integral computations agree with the integral coordinates in John Cremona's published tables for 5360n1, 21440u1 and 192960df1. The integral coordinates of 3015b1 agree as well. Its $x=1161/4$ point comes from the separate `S_integral_points` computation with `S=[2]` and `proof=True`. The replay requires the entire computed lists to match. [Cremona's curve tables](https://github.com/JohnCremona/ecdata) · [SageMath integral point methods](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/ell_rational_field.html)

For $t=1,2,6,75$, the positive square roots of $tF(t)$ are respectively $13,28,132,13185$. Substituting both signs into the quadratic formula gives the following candidates.

| $t$ | Two roots for $i$ |
|---|---|
| $1$ | $-2,-27/7$ |
| $2$ | $-1,-9/2$ |
| $6$ | $4,-7$ |
| $75$ | $1018/9,-149/3$ |

For $t=6,i=4$, the fold condition is $7\le9$ and direct substitution gives $3876+50388=2\cdot27132=54264$. In the neighboring row $n=18$ at the same start, the two sides are $34884$ and $37128$.

Felix Huber identified row 19 and gave the quartic reduction. The present argument proves completeness on the admissible range via four rank-one models. An independent Open Math Agents submission gives a Runge and strip argument for the large-offset portion of the span-three equation, along with further small-span equations. The general Pascal classification includes other shapes. [Huber's source note](https://oeis.org/A394957/a394957.txt) · [Independent short-span argument](https://github.com/lefttosolve2/open-math-agents/pull/265007)

In the SageMath 10.10 Python environment, run `python verify-span-three.py` in this directory. The topic's `replay.sh` checks the three Lean modules from source using the target's locked Mathlib environment. The theorem `PascalSpanThreeDescent.folded_collision_only_row_nineteen` takes the four coordinate bounds as `CurveLists`. The witness theorem checks row 19 directly without those hypotheses.

The Codex GPT-6 coordinator developed the descent, ran the curve computations and formalized the transfer. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is also available under the topic's Apache-2.0 license.

## The two other possible inner pairs

All span-three collisions in the folded half-row have the outer pair $(i,i+3)$. Strict increase forces this pairing, and the inner pair is one of $(i+1,i+1)$, $(i+1,i+2)$ or $(i+2,i+2)$. The last case is covered above.

For $(i+1,i+1)$ put $H=n-2i-6\ge0$. The same positive denominators clear the residual to
$$
(H-1)i^2+(3H^2+20H+13)i+H^3+15H^2+62H+54.
$$
For $H\ge1$ the expression is positive. At $H=0$ it is $-i^2+13i+54$. For $0\le i\le16$ this is $(16-i)(i+3)+6\ge6$. For $i\ge17$ it is $-(i-17)(i+4)-14\le-14$. Thus it has no admissible integer root. This gives a short algebraic proof of the span-three case of the earlier right-longer exclusions. [Earlier right-longer result](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2#issuecomment-8239134684)

For $(i+1,i+2)$ put $v=n-2i-3\ge3$. Clearing yields $(v^2-n-3)(n+1)$. Its zeros are exactly $n=v^2-3$, with $i=(v^2-v-6)/2$. For every integer $v\ge3$ this start is a nonnegative integer and satisfies the fold condition, so the whole balanced family is present. [Earlier balanced classification](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2)

The combined theorem `PascalSpanThree.collision_iff` classifies the three inner pairs. It uses the Sage coordinate lists only for the inner pair $(i+2,i+2)$.
