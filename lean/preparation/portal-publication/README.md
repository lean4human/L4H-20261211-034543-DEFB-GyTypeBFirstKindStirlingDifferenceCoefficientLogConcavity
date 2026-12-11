# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s conjecture on coefficient log-concavity of first-kind type B q-Stirling differences

## Original statement

    For every triple in the stated range, form the first-kind difference
    
    $$
    \begin{aligned}
    E^{n,p,j}(q)={}&e_{n-p}(X_n)e_{p-j}(X_p)e_{n-j}(X_{n-1})\\
    &-e_{n-p}(X_{n-1})e_{p-j}(X_{p-1})e_{n-j}(X_n).
    \end{aligned}
    $$
    
    Write $E^{n,p,j}(q)=\sum_{k\ge 0} a_k q^k$, including a zero coefficient at each missing power of $q$. Is the coefficient sequence log-concave for every triple? In other words, does $a_k^2\ge a_{k-1}a_{k+1}$ hold at every integer $k$ with $1\le k<\deg_q E^{n,p,j}$? If the difference is identically zero, there are no interior indices.

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, INTEGERS 26 (2026), article A108. Section 5, printed pages 15–16, at the sentence on numerical evidence in type B. DOI 10.5281/zenodo.22082106.

## Definitions and assumptions

    Let $n,p,j$ be integers with $1\le j\le p\le n$. Use Gy’s type B inputs $x_i(q)=\sum_{d=0}^{i}q^{2d}$ for $i\ge 1$, and write $X_m=(x_1,\ldots,x_m)$, with $X_0$ empty. For $m,d\ge 0$, let $e_d(X_m)$ denote the elementary symmetric polynomial evaluated at these entries. It sums the products of $d$ distinct entries, with $e_0(X_m)=1$ and $e_d(X_m)=0$ when $d>m$.
