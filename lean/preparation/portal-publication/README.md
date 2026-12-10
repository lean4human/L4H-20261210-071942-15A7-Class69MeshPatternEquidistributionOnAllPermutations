# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equidistribution of Class 69 mesh patterns on all permutations

## Original statement

    Let $I=\{0,1,2,3\}$ and let $P_a=(12,R_a)$ for $a\in I$ be the four mesh patterns of Class 69. Each shaded cell is indexed by its lower-left corner.
    
    $$
    \begin{aligned}
    R_0 &= \{(1,2),(1,1),(2,1),(0,0)\},\\
    R_1 &= \{(2,2),(0,1),(1,1),(1,0)\},\\
    R_2 &= \{(0,2),(1,1),(2,1),(1,0)\},\\
    R_3 &= \{(1,2),(0,1),(1,1),(2,0)\}.
    \end{aligned}
    $$
    
    In $\sigma\in S_n$, a pair of positions $i<j$ is an occurrence of $P_a$ if $\sigma(i)<\sigma(j)$ and every other position $r$ has its cell outside $R_a$. The two coordinates of that cell count the selected positions to the left of $r$ and the selected values strictly below $\sigma(r)$, respectively.
    
    Let $s_{n,k}(P_a)$ be the number of permutations in $S_n$ with exactly $k$ occurrences of $P_a$. For every $n,k\ge 0$ and every $a,b\in I$, does the following equality hold?
    
    $$
    s_{n,k}(P_a)=s_{n,k}(P_b)
    $$

## Source or original work

    Qi Fang, Shishuo Fu, Sergey Kitaev, Haijun Li, Xinyu Su and Ziyao Sun, On mesh patterns of short length: Equidistribution and enumeration, arXiv:2606.14367v1 (12 June 2026), DOI 10.48550/arXiv.2606.14367. §1, Remark 1.3 following Theorem 1.2, p. 3 (PDF p. 3). The abstract on p. 1 dates the conjecture to 2019. The opening paragraph of the concluding remarks on p. 17 identifies it as the last open equidistribution.

## Definitions and assumptions

    The parameters $n$ and $k$ are nonnegative integers. The set $S_n$ consists of all permutations of $\{1,\ldots,n\}$, with the unique empty permutation for $n=0$. The case $k=0$ counts avoiders.
