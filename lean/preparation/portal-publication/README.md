# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Recht–Ré noncommutative arithmetic–geometric mean conjecture for quadratic matrix products

## Original statement

    Let $P(\mathbf i)=A_{i_k}\cdots A_{i_1}$ for an ordered sample $\mathbf i=(i_1,\ldots,i_k)$. Does the operator norm of the average of $P(\mathbf i)^{\mathsf T}P(\mathbf i)$ without replacement always stay at or below the corresponding norm with replacement?
    
    $$
    \left\|\frac{(n-k)!}{n!}\sum_{\mathbf i\in\mathcal D_{n,k}}P(\mathbf i)^{\mathsf T}P(\mathbf i)\right\|_{\mathrm{op}}
    \le
    \left\|\frac{1}{n^k}\sum_{\mathbf i\in[n]^k}P(\mathbf i)^{\mathsf T}P(\mathbf i)\right\|_{\mathrm{op}}.
    $$

## Source or original work

    Benjamin Recht and Christopher Ré, Beneath the Valley of the Noncommutative Arithmetic-Geometric Mean Inequality: Conjectures, Case-Studies, and Consequences. First arXiv version, February 2012, page six, Conjecture Three dot One, Equation Three dot Two.

## Definitions and assumptions

    The number of matrices $n$ and their common dimension $d$ are arbitrary positive integers. The product length $k$ satisfies $0\le k\le n$. The matrices $A_1,\ldots,A_n\in\mathbb R^{d\times d}$ are real symmetric and positive semidefinite. Write $[n]=\{1,\ldots,n\}$ and let $\mathcal D_{n,k}$ be the ordered tuples in $[n]^k$ with pairwise distinct indices. For $k=0$ the single empty tuple has product $I_d$. The norm $\|\cdot\|_{\mathrm{op}}$ is induced by the Euclidean vector norm.
