# Quantitative sparsity of bounded-span Pascal pair-sum collisions

Fix positive integers $a,c,d$ with $a+c\le d$, and consider the
shape $(i,i+a,i+d-c,i+d)$ in the folded half of row $n$. Let
$v=n-2i-d\ge d$. For each such shape with $a>c$, the number of
collision rows $n\le N$ is $O(N^{1-1/(d-2)})$. Here $d\ge3$;
at $d=3$ the displayed bound is replaced by $O(\log(2+N))$.
More generally the exponent $d-2$ can be replaced by $D-1$, where
$D$ is the degree of the real algebraic asymptotic slope. A degree
two slope gives the logarithmic bound. Roth's theorem yields the
stronger $O_\eta(N^\eta)$ for every $\eta>0$ at every fixed
left-longer shape. The constants can depend on the shape.

## The inverse-offset strip

Set $b=d-c$. Use the geometric comparison root $\rho>1$ with
$P(\rho)=0$ for $P(r)=1+r^d-r^a-r^b$, and use the slope and
intercept from the fixed earlier proof. In particular,
$\alpha=1/(\rho-1)$ and $P'(\rho)>0$.
[Earlier proof and Lean source](https://github.com/ElonSG/L4H-20261230-174758-7FD9-HuberPascalPairSumsClassification/blob/d64406f0578d53f62ef1dcc700b3d4cf8b10eab1/docs/research/pascal-pair-sums/asymptotic.md)

Use $t=1/v$ and $s=i/v$, and put
$$
 G_k(s,t)=\prod_{j=0}^{k-1}\frac{s+1+(d-j)t}{s+(j+1)t},
 \qquad F(s,t)=1+G_d(s,t)-G_a(s,t)-G_b(s,t).
$$
All denominators are $\alpha>0$ at $(\alpha,0)$; the rational
function is smooth in a neighborhood there. For each collision,
$F(i/v,1/v)=0$ by the exact binomial ratio. At $t=0$,
$F(s,0)=P((s+1)/s)$ near $s=\alpha$, so with
$m=P'(\rho)/\alpha^2>0$,
$$
 F_s(\alpha,0)=-m.
$$
By continuity, there is a box $|s-\alpha|<\delta,\ |t|<\delta$
throughout which $F_s(s,t)<-m/2$ and the denominators stay positive.

Let $\beta$ be the intercept in the earlier proof. Its computation
states that $g(t)=F(\alpha+\beta t,t)$ satisfies
$g(0)=g'(0)=0$. Indeed substituting $s=\alpha+\beta t$ gives
exactly the earlier product with fixed affine offset $\beta$.
Taylor's theorem applied to $g$, with $g''$ bounded on a
sufficiently short closed interval, gives $|g(t)|\le C_0 t^2$.
The earlier strip bound with tolerance one gives
$|i-\alpha v-\beta|<1$ for all sufficiently large collision offsets.
Hence $i/v$ and $\alpha+\beta/v$ both lie in the same box for
those offsets. The mean value theorem on the horizontal segment
between them gives
$$
 \frac{m}{2}\left|\frac{i}{v}-\left(\alpha+\frac{\beta}{v}\right)\right|
 \le |F(i/v,1/v)-F(\alpha+\beta/v,1/v)|
 \le \frac{C_0}{v^2}.
$$
Multiplication by $v$ gives the claimed rate
$|i-\alpha v-\beta|\le C/v$, where $C=2C_0/m$.

## Counting the offsets

The polynomial $P$ is monic with constant term one, so the root
$\rho>1$ is irrational by the rational root theorem. Its transform
$\alpha$ is therefore irrational as well. The integer polynomial
$Q(X)=X^dP(1+1/X)$ is nonzero with constant term one, and
$P(1)=0$ gives $\deg Q\le d-1$. It follows that the degree
$D$ of $\alpha$ satisfies $2\le D\le d-1$.

Suppose $V\le v<w<2V$ are large collision offsets in one shape,
with starts $i,j$. Applying the strip to both shows
$$
   |\alpha q-p|\le 2C/V,\qquad q=w-v,\quad p=j-i.
$$
Liouville's inequality supplies a constant $L>0$ such that
$|\alpha-p/q|\ge L/q^D$ for positive $q$. One can reduce a
fraction first, since its reduced denominator is no larger than
$q$. Thus $q^{D-1}\ge LV/(2C)$. In an interval of width $V$
the number of collision offsets is at most
$1+(2C/L)^{1/(D-1)}V^{1-1/(D-1)}$.
Summing over dyadic intervals up to $N$ gives the claimed
power bound, or $O(\log(2+N))$ when $D=2$. The earlier strict
real-start comparison gives at most one collision start for each
offset, including the finitely many small offsets. Since $v\le n$,
the same upper bound holds for the number of rows up to $N$.

Roth's theorem gives, for each $\epsilon>0$, a positive
$L_\epsilon$ with $|\alpha-p/q|\ge L_\epsilon q^{-2-\epsilon}$.
To get a uniform positive constant, take the minimum of 1 and
the values $|\alpha-p/q|q^{2+\epsilon}$ over the finitely many
exceptional reduced fractions. The same spacing argument gives
exponent $1-1/(1+\epsilon)=\epsilon/(1+\epsilon)$.
Given $\eta>0$, choose $\epsilon>0$ with this exponent below $\eta$.
[K. F. Roth, *Mathematika* **2** (1955), pp. 1–20](https://doi.org/10.1112/S0025579300000644)

For any fixed upper bound on the span, there are finitely many
shapes. The earlier right-longer argument bounds the offsets by a
constant for each shape, and the balanced argument bounds the total
by $O(\sqrt N)$. Combining these with the Roth bound gives an
$O(\sqrt N)$ bound on rows carrying any collision within the span
bound. The balanced shape $d=2,\ a=c=1$ has $n=v^2-2$ for
each integer $v\ge2$; its admissible start is
$i=(v^2-v-4)/2$ for $v\ge3$, and $v=2$ gives a negative start
and is omitted. Thus the order $\sqrt N$ is attained for any
span bound at least two.

## An exact check at a fresh offset

For $d=7,\ a=2,\ c=1,\ v=20000$ the numerical affine estimate 148318.111874954 lies between
148318 and 148319. With the denominator cleared, the two real-start
residuals at these integers have opposite signs. The exact values
$W_0+W_7-W_2-W_6$, where
$W_k=\prod_{j=0}^{k-1}(i+v+7-j)\prod_{j=k}^{6}(i+j+1)$, are
419982957629040940299254628000 and
-1572047699718329216944302772800, respectively. The strict comparison
excludes a collision at this offset.

The Lean replay proves the inverse-offset strip, the polynomial spacing
inequality for this shape, and the exact residual values. The dyadic
count, Roth application, and all-shape row count above use the written
argument. The unrestricted classification remains open.
[Lean spread estimate and exact check](PascalCollisionQuantitative.lean) · [Replay](replay.sh)

Original contributions in this supplement are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
