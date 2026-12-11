# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum facet count for symmetric edge polytopes of three-path graphs

## Original statement

    For every integer $n\ge 10$ and all positive integers $x_1,x_2,x_3$ with $x_1+x_2+x_3=n+1$, prove that
    $$N\bigl(\operatorname{CB}(x_1,x_2,x_3)\bigr)
    \le
    \begin{cases}
    N\bigl(\operatorname{CB}(k-1,k-1,2)\bigr) & n=2k-1,\quad k\equiv 0\pmod{2},\\
    N\bigl(\operatorname{CB}(k,k-2,2)\bigr) & n=2k-1,\quad k\equiv 1\pmod{2},\\
    N\bigl(\operatorname{CB}(k,k,1)\bigr) & n=2k,\quad k\equiv 0\pmod{2},\\
    N\bigl(\operatorname{CB}(k+1,k-1,1)\bigr) & n=2k,\quad k\equiv 1\pmod{2}.
    \end{cases}$$
    The indicated triple in each case attains the maximum.

## Source or original work

    Benjamin Braun and Kaitlin Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, fourth arXiv version, July 2023. Section Five, page twenty, Conjecture Five dot Three.

## Definitions and assumptions

    The graph $\operatorname{CB}(x_1,x_2,x_3)$ is obtained by joining two common endpoints by three internally disjoint paths with the indicated numbers of edges. Two paths of length one give the same endpoint edge in the symmetric edge polytope. For a graph $G$ with edge set $E(G)$, let $e_u$ be the standard coordinate vector indexed by vertex $u$. Its symmetric edge polytope is
    $$P_G=\operatorname{conv}\bigl\{\pm(e_u-e_v):\{u,v\}\in E(G)\bigr\}.$$
    Write $N(G)$ for the number of facets of $P_G$ in its affine hull.
