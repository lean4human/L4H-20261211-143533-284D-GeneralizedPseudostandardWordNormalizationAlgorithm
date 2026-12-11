# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An effective normalizing algorithm for generalized pseudostandard words

## Original statement

    Let $A$ be a finite alphabet. A directive bi-sequence consists of letters $\delta_i\in A$ and involutory antimorphisms $\vartheta_i$ of $A^*$ for $i\ge1$. It generates an infinite word $u(\Delta,\Theta)$ by
    $$
    w_0=\varepsilon,\qquad w_{n+1}=(w_n\delta_{n+1})^{\vartheta_{n+1}}\qquad(n\ge0),
    $$
    where $(\Delta,\Theta)=((\delta_i)_{i\ge1},(\vartheta_i)_{i\ge1})$.
    
    A directive bi-sequence is normalized when its stages $(w_n)_{n\ge0}$ contain every prefix of $u(\Delta,\Theta)$ fixed by an involutory antimorphism of $A^*$. Find an effective normalizing algorithm for arbitrary finite alphabets, including ternary alphabets. Given any directive bi-sequence, the algorithm must inspect finite prefixes of the input pair and output a normalized pair $(\widetilde\Delta,\widetilde\Theta)$ satisfying
    $$
    u(\widetilde\Delta,\widetilde\Theta)=u(\Delta,\Theta).
    $$
    The output must use involutory antimorphisms and must satisfy the normalization condition for every input pair.

## Source or original work

    Josef Florian and Ľubomíra Dvořáková, On periodicity of generalized pseudostandard words, arXiv 1508.02020v1 (9 August 2015). Journal version in the Electronic Journal of Combinatorics, volume 23, issue 1, article P1.2, 2016, DOI 10.37236/4771. The opening paragraph of Section Six on printed page Twenty.

## Definitions and assumptions

    Here $A^*$ is the set of finite words over $A$, with concatenation and empty word $\varepsilon$. An involutory antimorphism $\vartheta$ satisfies $\vartheta(vw)=\vartheta(w)\vartheta(v)$ and $\vartheta(\vartheta(w))=w$ for all finite words $v,w$. For a finite word $x$, the closure $x^{\vartheta}$ is the shortest word fixed by $\vartheta$ having $x$ as a prefix. The formal target uses one computable query taking the size of the alphabet, the positive index of a requested output entry, and a finite prefix of the input pair. A finite alphabet is encoded by the integers from zero up to its size minus one. Each antimorphism is encoded by its table of letter images, extended to finite words by applying the table and reversing the result. For each output index, the algorithm tries input prefixes in increasing order of length, starting with the empty prefix, until the query first returns the output letter and table. This must terminate at every output index for every input directive pair.
