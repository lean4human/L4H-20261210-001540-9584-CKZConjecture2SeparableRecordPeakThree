# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chen–Kitaev–Zhang Conjecture 2 on the peak at three for separable permutation records

## Original statement

    For a positive integer $n$, a permutation of $\{1,\ldots,n\}$ is separable if it avoids the classical patterns $2413$ and $3142$. Avoidance means that no four entries in increasing order of position have the same relative order as either pattern. A separable permutation is reducible if it has a cut into a nonempty prefix and a nonempty suffix such that every prefix value is smaller than every suffix value. It is irreducible if it has positive length and has no such cut.
    
    The statistics $\mathrm{rmax}$ and $\mathrm{lmax}$ count entries strictly larger than every entry to their right and left, respectively. The statistics $\mathrm{rmin}$ and $\mathrm{lmin}$ count entries strictly smaller than every entry to their right and left, respectively.
    
    For each of $\mathrm{rmax}$ and $\mathrm{lmin}$ on irreducible separable permutations and $\mathrm{lmax}$ and $\mathrm{rmin}$ on reducible separable permutations, let $a(n,k)$ count the permutations of length $n$ with exactly $k$ records of the indicated kind. Chen, Kitaev and Zhang conjecture that for each of these four choices, every $n\ge 5$ and every nonnegative integer $k$ satisfy
    
    $$
    \begin{aligned}
    a(n,k)&\le a(n,k+1) &&\text{if }k<3,\\
    a(n,k+1)&\le a(n,k) &&\text{if }3\le k,\\
    a(n,k)&\le a(n,3) &&\text{for every }k.
    \end{aligned}
    $$

## Source or original work

    Joanna N. Chen, Sergey Kitaev and Philip B. Zhang, Distributions of statistics on separable permutations, arXiv:2404.18517v1 (2024). Journal reference: Discrete Applied Mathematics 355 (2024), 169–179, doi:10.1016/j.dam.2024.05.004. arXiv:2404.18517v1, §3, Conjecture 2 and Table 4, p. 17. Definitions of the classes appear on pp. 1–2 (§1 and §1.1) and of the statistics on p. 5 (§1.2).

## Definitions and assumptions

    The length $n$ and the index $k$ are integers with $n\ge 5$ and $k\ge 0$. Positions whose indicated side is empty count as records. The counts at $k=0$ and $k>n$ are zero. The three weak inequalities allow ties at the peak.
