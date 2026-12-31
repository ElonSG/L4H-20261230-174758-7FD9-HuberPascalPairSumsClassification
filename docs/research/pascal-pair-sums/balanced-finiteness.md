# Finiteness at every fixed balanced Pascal shape

Fix $d\ge2$ and $1\le a\le d-a$. A balanced collision in the folded
half-row has indices $(i,i+a,i+d-a,i+d)$ and offset $v=n-2i-d\ge d$.
Except for $(d,a)=(2,1),(3,1),(4,2)$, each fixed shape has only finitely
many collisions. This extends the all-row check through span 60 to
a finiteness result at every fixed span. For a fixed cutoff $D\ge4$,
the number of collision rows up to $N$ is $3\sqrt N+O_D(1)$.
[Earlier exact balanced classification through span 60](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2)
[Fixed unequal-shape finiteness](https://github.com/lean4human/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/issues/2#issuecomment-8243613682)

## The integer displacement from a square

Use the doubled coefficient products from the issue opening. At
$n=v^2-K$ they are
$$
 W_k(v,K)=\prod_{j=0}^{k-1}(v^2+v+d-K-2j)
            \prod_{j=k}^{d-1}(v^2-v-d-K+2j+2).
$$
Write $F(v,K)=W_0+W_d-W_a-W_{d-a}$. At any fixed $v$, the sign of
$F$ at real $n\ge d+v$ is the sign of the right gap sum minus the
left gap sum. The quotient of the two sums strictly decreases in
$n$, since $i=(n-v-d)/2$ and the earlier real-start comparison
applies. We use this also when the two test rows have the wrong
parity to be integer starts.

For fixed real $K$, put $t=1/v$, $A=1-K$,
$\sigma_j=1$ for $j<k$ and $-1$ otherwise,
and $c_j=d-1-2j$. Then $W_k/v^{2d}$ is the product of
$1+\sigma_j t+(A+\sigma_j c_j)t^2$. Let $S=2k-d$,
$h=k(d-k)$, and $B_j=A+\sigma_j c_j$. The following sums follow
from $\sum_{j=0}^{k-1}c_j=k(d-k)$ and $\sum_{j=0}^{d-1}c_j=0$:
$$
 \sum_j \sigma_j=S,\quad
 \sum_j B_j=dA+2h,\quad
 \sum_j \sigma_j B_j=AS,\quad
 \sum_j B_j^2=dA^2+4Ah+\sum_j c_j^2.
$$

The first four coefficients of the formal logarithm of the
normalized product are
$$
 L_1=S,\quad L_2=\sum B_j-d/2,\quad L_3=(1/3-A)S,\quad
 L_4=-\tfrac12\sum B_j^2+\sum B_j-d/4.
$$
The coefficient of $t^2$ in the product is $L_2+S^2/2$, independent
of $k$ because $S^2=d^2-4h$. Odd coefficients cancel in $F$
because reversing the factors gives $W_{d-k}(v,K)=W_k(-v,K)$.
The coefficient of $t^4$ in the product is
$$
 E_4(k)=L_4+SL_3+L_2^2/2+S^2 L_2/2+S^4/24.
$$
Substitute $S^2=d^2-4h$ and the stated sums. This gives
$$
 E_4(k)-E_4(0)=2h\left(-K+\frac{d^2-2h+4}{3}\right).
$$
Consequently the first potentially nonzero coefficient of
$F(v,K)/v^{2d}$ is that of $t^4$, namely
$$
 4a(d-a)(K-K_*),\qquad
 K_*=\frac{d^2+(d-2a)^2+8}{6}.
$$

For $K=K_*-1$ and $K=K_*+1$, the limiting coefficients have
opposite signs. The test rows $n=v^2-K$ are admissible real starts
for all sufficiently large $v$. By the strict gap-ratio comparison,
every sufficiently large collision satisfies $|K-K_*|<1$.
Only finitely many integers $K$ are in this interval. For each
one with $K\ne K_*$ the coefficient of $t^4$ is nonzero, so the
polynomial $F(v,K)$ has finitely many roots. This step supplies a
fixed bounded displacement from a square. The earlier
$O(v)$-width interval alone would not suffice.

## Evaluation when the leading coefficient vanishes

It remains to consider $K=K_*$ if it is integral. For $d\ge5$,
$d^2+8>6d$ since $(d-2)(d-4)>0$, and therefore $K_*>d$.
We now evaluate the polynomial at $v=0$ to see that it is nonzero.
This evaluation need not be an admissible collision. At $v=0$ all
factors of $W_0$ are nonzero. Reflection gives $W_d=W_0$ and
$W_{d-a}=W_a$, and
$$
 \frac{W_a(0,K_*)}{W_0(0,K_*)}
   =\prod_{j=0}^{a-1}\frac{K_*-d+2j}{K_*+d-2j-2}.
$$
Every factor belongs to $(0,1)$ because $K_*>d$ and $2j\le d-2$.
Thus $F(0,K_*)=2(W_0-W_a)\ne0$. The polynomial at the exceptional
displacement also has finitely many roots. For $d=4,a=1$,
$K_*=14/3$ is not integral, so the leading coefficient argument
already applies. The other cases at $d\le4$ are the three known
balanced families with $n=v^2-d$.

The strict comparison gives at most one start for each of the
finitely many remaining small offsets. For a fixed cutoff,
combine the finitely many shapes, use the unequal-shape result,
and count the square-neighbor families whose spans are included.
Their row sets are disjoint for all sufficiently large $v$. This
gives $3\sqrt N+O_D(1)$ for $D\ge4$, $2\sqrt N+O(1)$ for $D=3$,
and $\sqrt N+O(1)$ for $D=2$. The finiteness result does not exclude
additional rows as the allowed span grows with $N$.

## An exact check beyond the earlier span range

At $(d,a,K)=(61,2,1163)$ the coefficient of $t^4$ vanishes,
and the directly multiplied product gives the coefficient of
$t^6$ in $F/v^{2d}$ as $-507660544$. Increasing $K$ by one raises
the coefficient of $t^4$ by 472. For $(d,a,K)=(62,2,1204)$,
the same product gives the $t^4$ coefficient 640. These checks
exercise both the vanishing and nonvanishing leading coefficients.
[Exact coefficient replay](balanced-leading.rs)

The same Rust replay checks 12,288 exact fourth-coefficient comparisons
for every balanced shape through span 128 at three integer values of
$K$ per shape. Lean separately verifies the fourth-coefficient algebra,
the strict inequality $K_*>d$ for $d>4$, and the product bound at zero.
The asymptotic sign and finite-root argument above give the conclusion
for arbitrary fixed span.
[Lean checks](PascalBalancedFiniteness.lean) · [Lean replay](replay.sh)

Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
