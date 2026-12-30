# Stable supports of small symmetric threshold-linear networks

**Cyrus White (whiteshade15)**. 30 December 2026. Not refereed.

*AI disclosure.* The proof, the programs and this text were produced by an AI assistant (Claude, by Anthropic) at the author's request, and re-checked by separate instances of the same assistant acting as reviewers. No human has checked the proof or refereed this note.

## 1. The question

A threshold-linear network on n neurons is the system

dx/dt = −x + [Wx + θ]₊.

Here W is real and symmetric, W_ii = 0, and the input θ > 0 is the same for all neurons. A nonempty set σ is a *stable support* if there is a fixed point x with x_i > 0 for i ∈ σ and x_i = 0 for i ∉ σ, such that (I − W) restricted to σ is positive definite and (Wx + θ)_k < 0 for every k ∉ σ. Stability is therefore strict: a fixed point that receives an input exactly equal to 0 outside its support is not counted.

F(W) denotes the family of all stable supports. It is an antichain: no member contains another. Curto and Morrison [CM] write that "it is an open question to determine which antichains in the Boolean lattice can be realized as the set of fixed point supports for a symmetric W". We answer this for n = 3, 4, 5, with the definition above. It is narrower than theirs, which allows an input exactly equal to 0 outside the support. The networks in `realizations.txt` have no such ties (see section 2), so every family on our lists is also realized in their sense. We have not proved that no other family appears when ties are counted.

## 2. Result

**Theorem.** Up to a permutation of the neurons, and among the antichains of nonempty sets, the empty family included, the families F(W) are exactly

- 7 of the 9 antichains for n = 3,
- 18 of the 29 antichains for n = 4,
- 60 of the 209 antichains for n = 5.

The lists are in `realizations.txt`, with a rational network for each family. The largest number of stable supports is 3, 4 and 6; these values are not new (see [SSL] for 4 and 6).

A network is *bounded* if I − W is strictly copositive. It has *no ties* if no fixed point with I − W positive definite on its support receives an input exactly equal to 0 outside the support.

**Theorem (bounded networks).** The families F(W) of bounded networks without ties are the same lists without the empty family and without the families of k singletons, 1 ≤ k ≤ n − 2. This leaves 5, 15 and 56 families.

What is proved where:

| Claim | Lean | Written proof | `verify.py` |
|---|---|---|---|
| the lists of 7, 18 and 60 families are complete and correct | yes | rules in section 3 | yes, using the rules of section 3 |
| no two families on a list are equivalent | yes | | yes |
| numbers of antichains (9, 29, 209) | no | | yes |
| bounded networks (5, 15, 56) | no | section 4 | yes, using section 4 |

## 3. The impossibility rules

Put C_ij = W_ij + 1 for i ≠ j and C_ii = 0. Then σ is a stable support if and only if there is a probability vector p with support σ and a number λ < 1 such that (Cp)_i = λ on σ, (Cp)_k < λ outside σ, and v′Cv < 0 for every nonzero v supported in σ with zero sum. (Take p = x/Σx and λ = 1 − θ/Σx.) So stable supports are supports of strict local maxima of p′Cp on the simplex.

Each rule says that some supports cannot all be stable, whatever the other supports are; R3 is about the whole family.

- **R1.** {i,k}, {j,k} and any support containing both i and j.
- **R2.** P∪A∪B, P∪A∪C and P∪B∪C, where A, B, C are nonempty and P, A, B, C are disjoint, in three cases: (i) |A| = |B| = |C| = 1; (ii) |A| = |B| = 1 and |P| ≤ 1; (iii) P empty, |A| = 1 and |B| = |C| = 2.
- **R3.** F(W) is never made of exactly n − 1 singletons.
- **R4.** {1,2}, {1,3,4}, {1,3,5}, {2,4,5}.
- **R5.** {1,2,3}, {1,2,4}, {1,2,5}, {3,4,5}.
- **R6.** {1,2,3}, {1,2,4}, {1,2,5}, {1,3,4,5}.
- **R7.** {1,2}, {1,3,4}, {1,3,5}, {2,3,4,5}.

R1 is short enough to give here. If {i,k} is stable then p_i = p_k = 1/2 and the condition at j gives C_ik > C_ij + C_jk. In the same way C_jk > C_ij + C_ik. Adding, C_ij < 0. But if i and j lie in one stable support, v = e_i − e_j gives C_ij > 0. The other proofs are in the Lean files: `Rules.lean` (R1, R2 (i), R3), `Rule2ii.lean`, `Five.lean` (R4) and `FiveB.lean` (R2 (iii), R5, R6, R7). R1, R2 (i), R2 (ii) and R3 are proved for every n, the others for n = 5.

Among the 149 impossible families for n = 5, the first rule that applies is R1 for 79, R2 for 65, and one each for R3 to R7. That every antichain not on the list falls under a rule is a finite check, done in Lean by a search that is proved to miss nothing.

## 4. Bounded networks

If p is as in section 3, then p′(I − W)p = 1 − p′Cp on the simplex, so the network is bounded if and only if p′Cp < 1 on the whole simplex.

**Proposition.** A bounded network without ties realizes neither the empty family nor a family of k singletons with 1 ≤ k < n.

*Proof.* Suppose that the stable supports are exactly {1}, …, {k} (none if k = 0), with k < n. If {i} is stable, the condition outside the support gives C_ij < 0 for all j ≠ i.

Among the maxima of y′Cy on the face of the simplex spanned by the neurons i > k, take y with minimal support, and let λ be its value. Then λ ≥ 0, because the vertices have value C_ii = 0, and λ < 1, because the network is bounded.

The form is negative on nonzero vectors of zero sum supported in the support of y. Otherwise there is such a vector u ≠ 0 with u′Cu ≥ 0. Since y′Cu = 0, the value at y + su is λ + s²u′Cu ≥ λ, so y + su stays a maximum until it reaches a smaller support, a contradiction.

Outside the support of y, (Cy)_i ≤ λ for i > k because y is a maximum, and (Cy)_i < 0 ≤ λ for i ≤ k. As λ < 1, y/(1 − λ) is a fixed point for θ = 1 with I − W positive definite on its support. Without ties the inequalities are strict, so the support of y is stable. It is contained in {k+1, …, n}, so it is none of {1}, …, {k}: a contradiction. ∎

The case k = n − 1 is also excluded by R3 for all networks. All other families on the lists have a bounded network without ties in `realizations.txt` (lines marked `B`), which gives the second theorem.

The hypothesis on ties is needed. For n ≥ 2, the network with C = 0 (that is, W_ij = −1 for i ≠ j) is bounded and has no strictly stable support.

## 5. Earlier work

- **Curto and Morrison** [CM] prove that the supports form an antichain and state the question. They also prove (Theorem 1.3) that the maximal cliques of any graph are the stable supports of some symmetric network with zero diagonal. This already gives 4 of our 7 families for n = 3, 11 of our 18 for n = 4 and 34 of our 60 for n = 5. The same construction, with entries 0 on the diagonal and ±1 elsewhere, is attributed to [CV] in [BCV2] and [BBS] under the name of clique matrices; Hong and Pego [HP] also describe it. What we add is the other families and the proof that the lists are complete.
- **Su, Sesanker and Lui** [SSL] treat the population genetics model, where the matrix is symmetric and its diagonal is assumed strictly decreasing, r₁₁ > r₂₂ > … > r_kk. Under that convention, which fixes the order of the alleles, they find 14 patterns for three alleles, 117 for four (existence by simulation) and at least 2,351 for five (by simulation). Equal diagonal entries are excluded by their assumption, so their counts and ours are not directly comparable. They also state that at most 4 and 6 equilibria are stable for four and five alleles.
- **Broom, Cannings and Vickers** [BCV1] study the largest number of local maxima of a quadratic form on the simplex for symmetric matrices, and quote from [VC] the case (i) of rule R2. That rule is therefore not new. They do not classify families for a constant diagonal.
- **Broom, Cannings and Vickers** [BCV2] study "patterns of ESS's" for general payoff matrices. They report that the list of maximal patterns is complete for four strategies and not for five. They may assume a zero diagonal without loss of generality, because subtracting a constant from a column changes nothing. That operation destroys symmetry, so it does not reduce our problem to theirs.
- The survey [BBS] describes exclusion rules (the antichain rule and case (i) of R2) and clique matrices, and mentions no classification for symmetric matrices with a constant diagonal.

**Not read.** We found no free access to Vickers and Cannings [VC], Cannings and Vickers [CV], or Cannings, Tyrer and Vickers [CTV], which according to [BCV2] and [BBS] treats symmetric matrices. We know them only through the papers above. The same holds for three papers cited there: Vickers and Cannings, "On the number of stable equilibria in a one locus, multiallelic system" (J. Theor. Biol. 131 (1988), 273–277), and Cannings and Vickers, "Patterns and invasions of evolutionarily stable strategies" (Appl. Math. Comput. 32, 227–253) and "The genealogy of patterns of ESS's" (IMS Lecture Notes 18 (1991), 193–204). The last one is on Project Euclid, but the automated tools used here could not open it. Part of our lists or rules may be in these papers. A search of arXiv, OpenAlex and the web on 30 December 2026 (a Zenodo search was only partly possible) found no classification for a constant diagonal, which does not prove that there is none.

## References

- [BBS] D. T. Bishop, M. Broom, R. Southwell, "Chris Cannings: A Life in Games", Dynamic Games and Applications (2019), doi:10.1007/s13235-019-00343-x.
- [BCV1] M. Broom, C. Cannings, G. T. Vickers, "On the number of local maxima of a constrained quadratic form", Proc. R. Soc. Lond. A 443 (1993), 573–584.
- [BCV2] M. Broom, C. Cannings, G. T. Vickers, "Sequential methods for generating patterns of ESS's", J. Math. Biol. 32 (1994), 597–615.
- [CM] C. Curto, K. Morrison, "Pattern completion in symmetric threshold-linear networks", arXiv:1512.00897.
- [CTV] C. Cannings, J. P. Tyrer, G. T. Vickers, "Routes to polymorphism", J. Theor. Biol. 165 (1993), 213–223. Not read.
- [CV] C. Cannings, G. T. Vickers, "Patterns of ESS's II", J. Theor. Biol. 132 (1988), 409–420. Not read.
- [HP] W. E. Hong, R. L. Pego, "Exclusion and multiplicity for stable communities in Lotka-Volterra systems", arXiv:2102.00611.
- [SSL] L. Su, C. Sesanker, R. Lui, "Coexisting stable equilibria in a multiple-allele population genetics model", arXiv:1108.5110.
- [VC] G. T. Vickers, C. Cannings, "Patterns of ESS's I", J. Theor. Biol. 132 (1988), 387–408. Not read.
