# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Geraci–Kunin–Seceleanu’s Boolean rank conjecture

## Original statement

    Let $C$ be any finite binary matrix. Suppose that $C$ has $k$ redundant column indices and that $\ell\le k$ of them are not simply redundant. Let $\rho(C)$ be its reduced matrix.
    
    Does $\operatorname{brank}(C)=\operatorname{brank}(\rho(C))+\ell$ always hold?

## Source or original work

    Juliann Geraci, Alexander B. Kunin and Alexandra Seceleanu, Adjoints of Morphisms of Neural Codes, arXiv:2603.10837v1 (2026), Section 7.3, Conjecture 7.3, p. 23. Redundancy and reduction are defined in §2.3, p. 6, and Boolean rank in §6, p. 20.

## Definitions and assumptions

    The Boolean rank of an $m\times n$ binary matrix is the least inner dimension $r$ of an exact factorization $C=VH$, with $(VH)_{ij}=\bigvee_{a=1}^{r}(V_{ia}\land H_{aj})$. The empty OR is $0$.
    
    A column index $j$ is redundant if its column is the entrywise conjunction of a subset of the other indexed columns. The empty conjunction is the all-ones column. Redundancy is simple if some witness uses zero or one index. Count $k$ and $\ell$ in the original matrix, before any deletions.
    
    To form $\rho(C)$, delete all zero columns first. Then delete one currently redundant column at a time, testing redundancy on the surviving indices, until the remaining columns are irredundant. Their projection can be taken in any order. The source gives uniqueness of the reduced code up to permutation of coordinates.
