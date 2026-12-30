# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which Pascal rows have repeated pair sums?

## Original statement

    For each integer $n\ge 0$ put $h=\lfloor n/2\rfloor$ and $B_k=\binom{n}{k}$. The distinct entries in row $n$ of Pascal's triangle are $B_0,\ldots,B_h$. Form the set
    $$S_n=\{B_i+B_j:0\le i\le j\le h\},\qquad M_n=\binom{h+2}{2}.$$
    A pair may use the same entry twice. Each pair is unordered and each sum is counted only once. There are $M_n$ pairs.
    
    Let $$L=\{6,7,19,52\}\cup\{d^2-t:d\in\mathbb Z,\ d\ge4,\ t\in\{2,3,4\}\}.$$ Is it true for every integer $n\ge0$ that
    $$|S_n|<M_n\quad\Longleftrightarrow\quad n\in L\,?$$

## Source or original work

    Felix Huber stated the finite observation and full conjecture. The Lean reduction by PieLord757 gives the listed direction, and Jakeybakeypants proves necessity through row four hundred.

## Definitions and assumptions

    For each integer $n\ge 0$ put $h=\lfloor n/2\rfloor$ and $B_k=\binom{n}{k}$. The distinct entries in row $n$ of Pascal's triangle are $B_0,\ldots,B_h$. Form the set
    $$S_n=\{B_i+B_j:0\le i\le j\le h\},\qquad M_n=\binom{h+2}{2}.$$
    A pair may use the same entry twice. Each pair is unordered and each sum is counted only once. There are $M_n$ pairs.
