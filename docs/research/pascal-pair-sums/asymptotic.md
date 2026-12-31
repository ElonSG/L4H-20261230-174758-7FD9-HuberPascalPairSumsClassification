# Sparse rows for bounded-span Pascal collisions

For an admissible collision
\[
B_i+B_{i+d}=B_{i+a}+B_{i+d-c},\qquad B_k=\binom nk,\qquad
v=n-2i-d\ge d,
\]
fix positive integers \(a,c,d\) with \(a+c\le d\). If \(a\ne c\), the
set of rows admitting such a collision has natural density zero.
The balanced case gives a square-root bound, so the same density
conclusion holds for all shapes up to any fixed span.

## The asymptotic starting index

Suppose \(a>c\), and write \(b=d-c\). The earlier geometric comparison
defines \(\rho>1\) by the equality of the two sums of powers on
\([0,a-1]\) and \([b,d-1]\). Equivalently
\[
P(\rho)=0,\qquad P(r)=1+r^d-r^a-r^b.
\]
Indeed, for \(r>1\), \(P(r)\) equals \(r-1\) times the right
geometric sum minus the left. At equality, the derivative of that
difference is positive. Multiplying it by \(\rho\) gives the
difference between the sums with each power weighted by its
exponent, and every right exponent is at least \(a\) while every left
exponent is strictly smaller. Hence \(P'(\rho)>0\).

Let \(\alpha=(\rho-1)^{-1}\). For a fixed real number \(u\), put
\(i=\alpha v+u\) and \(t=1/v\), and extend the normalized coefficient
ratio to real starts by its finite product:
\[
 G_k(t,u)=\prod_{j=0}^{k-1}
 \frac{\alpha+1+(u+d-j)t}{\alpha+(u+j+1)t}.
\]
At nonnegative integer starts this product is exactly \(B_{i+k}/B_i\).
Each denominator is nonzero in a neighborhood of \(t=0\).
Since \((\alpha+1)/\alpha=\rho\), the product has value \(\rho^k\) at zero
and derivative
\[
 \frac1\alpha\sum_{j=0}^{k-1}
 \rho^{k-1}\bigl(u+d-j-\rho(u+j+1)\bigr).
\]
Write \(C_k\) for the sum on the right with \(u=0\), with \(C_0=0\), and put
\(Q=C_d-C_a-C_b\). Taking the same signed combination as in the
collision equation gives
\[
 F_u(t)=1+G_d(t,u)-G_a(t,u)-G_b(t,u),\qquad
 F_u(0)=0,\quad F'_u(0)=\frac{Q-u(\rho-1)P'(\rho)}{\alpha}.
\]
Define
\[
 \beta=\frac{Q}{(\rho-1)P'(\rho)}.
\]
For any \(\epsilon>0\), the two derivatives for \(u=\beta-\epsilon\)
and \(u=\beta+\epsilon\) are respectively positive and negative.
Their residuals have those signs for all sufficiently small
positive \(t\). These two real starts are both nonnegative once
\(v\) is large.

To transfer the signs, use the normalized gaps for a real starting
index \(x\ge0\). If \(D_j(x)=\prod_{\ell<j}(x+v+d-\ell)/(x+\ell+1)\),
then \(D_{j+1}-D_j\) is positive and its successive ratios have
the same formula as at integer starts:
\[
 \frac{D_{j+2}-D_{j+1}}{D_{j+1}-D_j}
 = \frac{v+d-2j-3}{v+d-2j-1}\frac{x+v+d-j}{x+j+2}.
\]
Each such ratio strictly decreases with \(x\). Thus, for \(x<y\),
each right gap divided by each left gap is larger at \(x\) than at
\(y\). Summing cross-products shows the same strict decrease for
the quotient of the two entire gap sums. Its sign relative to one
agrees with the sign of \(F_u(t)\). Any collision with sufficiently
large \(v\) therefore satisfies
\[
 |i-\alpha v-\beta|<\epsilon.
\]
In particular every sequence of collisions of this fixed shape with
\(v\) tending to infinity has \(i-\alpha v\) tending to \(\beta\).

## The density conclusion

The monic integer polynomial \(P\) has constant term one. Its
only possible rational roots are \(1\) and \(-1\), so \(\rho>1\)
and \(\alpha\) are irrational. Fix a positive integer \(H\).
The finitely many numbers \(\alpha h\), \(1\le h\le H\), have
positive minimum distance \(\delta\) from the integers. Apply the
last inequality with \(\epsilon=\delta/2\) at two sufficiently large
collision offsets \(v<w\). If \(1\le w-v\le H\), then \(\alpha(w-v)\)
would be at distance less than \(\delta\) from the integer difference
of their starts, a contradiction.

Thus the number of collision offsets up to \(V\) is at most a
shape-dependent constant plus \(V/(H+1)+1\). Since this holds for
every \(H\), the count is \(o(V)\). For each fixed offset, strict
decrease of the quotient of the gap sums gives at most one collision
start. Also \(v\le n\), so the number of collision rows up to \(N\)
is \(o(N)\) for this shape. The right-longer orientation has only
finitely many offsets by the gap-mass bound. A finite union over
shapes preserves density zero.

## Balanced shapes

When \(a=c\), both gap intervals have the same number of terms. If
all successive gap ratios exceed one, all gaps in the right
interval exceed all gaps in the left. If every ratio is less than
one, the reverse holds. Equality therefore forces the minimum
adjacent ratio to be at most one and the maximum to be at least one.
Both factors in the adjacent ratio formula decrease with \(j\).
At \(j=d-2\) and \(j=0\) respectively, the two inequalities are
\[
\frac{(v-d+1)(i+v+2)}{(v-d+3)(i+d)}\le1,\qquad
1\le\frac{(v+d-3)(i+v+d)}{(v+d-1)(i+2)}.
\]
Clearing positive denominators and substituting \(n=2i+v+d\) gives
\[
(v-d+2)^2-2\le n\le(v+d-2)^2-2.
\]
In particular there are at most \(O(\sqrt N)\) possible offsets for
rows \(n\le N\) at any fixed balanced shape. At most one start per
offset is possible by the same strict comparison. Combining this
with the unequal case proves density zero for rows with any
collision of bounded span, including the known balanced families.
At the smallest balanced span \(d=2\), the two bounds coincide with
Huber's exact family \(n=v^2-2\).

## An exact check at a fresh offset

For \((d,a,c)=(7,2,1)\), the geometric equation is
\(\rho^6-\rho-1=0\). The first-order prediction for the real zero at
\(v=10000\) is approximately \(74092.36\). Clearing denominators gives
the exact residuals
\[
\begin{array}{c|r}
i & W_0+W_7-W_2-W_6\\
\hline
74092 & 17410832069017906850002721280\\
74093 & -13611915858100202309231136000.
\end{array}
\]
Here \(W_k=\prod_{j=1}^k(i+v+8-j)\prod_{j=k+1}^7(i+j)\).
These signs exclude a collision at this offset, by the strict
comparison above. At \(v=1000\) the prediction \(7289.19\) and the exact
consecutive sign bracket \(7291,7292\) still differ. The asymptotic
statement supplies no threshold for rounding the prediction at
those test offsets.

The unrestricted span problem and the finiteness of collisions for
an individual left-longer shape remain open.
