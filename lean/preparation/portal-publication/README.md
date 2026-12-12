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

## Source attribution

Authors: Josef Florian, Ľubomíra Dvořáková

Location: The opening paragraph of Section Six on printed page Twenty.

Blondin Massé, Paquin, Tremblay, and Vuillon gave the binary normalization algorithm reproduced as Theorem Four. Florian and Dvořáková gave restricted ternary transformations in Section Three. TrureTuring formalized the existence of a normalized directive for the same word as an auxiliary result in its proof of the periodicity conjecture. Florian, Veselá and Dvořáková subsequently gave the algorithm for an alphabet of size three. That algorithm handles the ternary case of the question.

Previous manuscript commit: `210dc8c89f07e9ea63df9dcb2db85a65529809d5`

## 中文题面

设 $A$ 是有限字母表。指令双序列由每个 $i\ge1$ 的字母 $\delta_i\in A$ 和 $A^*$ 上的对合反同态 $\vartheta_i$ 组成。令 $(\Delta,\Theta)=((\delta_i)_{i\ge1},(\vartheta_i)_{i\ge1})$，并通过
$$
w_0=\varepsilon,\qquad w_{n+1}=(w_n\delta_{n+1})^{\vartheta_{n+1}}\qquad(n\ge0)
$$
生成无限词 $u(\Delta,\Theta)$。

若阶段词列 $(w_n)_{n\ge0}$ 包含 $u(\Delta,\Theta)$ 的每个被 $A^*$ 上某个对合反同态固定的前缀，则称该指令双序列已归一化。请为每个有限字母表，特别是三元字母表，寻找有效的归一化算法。算法应读取输入指令双序列的有限前缀，并输出归一化双序列 $(\widetilde\Delta,\widetilde\Theta)$，满足
$$
u(\widetilde\Delta,\widetilde\Theta)=u(\Delta,\Theta).
$$
输出须由字母序列和对合反同态序列组成，并对每个输入指令双序列满足归一化条件。
