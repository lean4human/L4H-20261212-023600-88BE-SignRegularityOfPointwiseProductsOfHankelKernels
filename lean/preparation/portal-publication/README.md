# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sign regularity of pointwise products of Hankel kernels

## Original statement

    Suppose the Hankel kernels $(x,y)\mapsto F(x+y)$ and $(x,y)\mapsto G(x+y)$ are both sign regular of all orders on $X\times Y$. For every such choice of sets and functions, is the pointwise product
    $$
    (x,y)\mapsto F(x+y)G(x+y)
    $$
    also sign regular of all orders on $X\times Y$?

## Source or original work

    Dmitrii Karp, Anna Vishnyakova and Yi Zhang, Unimodality preservation by ratios of functional series and integral transforms, arXiv preprint, revised March 2025. Section Three, page nine, closing paragraph of Example Eleven.

## Definitions and assumptions

    Let $X,Y\subseteq\mathbb{R}$ and let $F,G:X+Y\to\mathbb{R}$, where $X+Y=\{x+y\mid x\in X,\ y\in Y\}$. A real kernel $K$ on $X\times Y$ is sign regular of all orders if for every positive integer $m$ there exists a sign $\varepsilon_m\in\{-1,1\}$ such that
    $$
    \varepsilon_m\det\bigl[K(x_i,y_j)\bigr]_{i,j=1}^{m}\geq 0
    $$
    for every $x_1<\cdots<x_m$ in $X$ and every $y_1<\cdots<y_m$ in $Y$.
