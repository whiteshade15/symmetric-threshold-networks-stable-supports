# Which memories can coexist in a small symmetric threshold-linear network?

In a symmetric threshold-linear network with zero diagonal and the same positive input everywhere, the sets of active neurons ("supports") of the stable fixed points form a family of nonempty subsets of {1, …, n}. C. Curto and K. Morrison ([arXiv:1512.00897](https://arxiv.org/abs/1512.00897)) call it "an open question to determine which antichains in the Boolean lattice can be realized". This repository answers it for **n = 3, 4 and 5**, with a proof in Lean 4, when stability is strict: every silent neuron must receive a strictly negative total input. Their definition also allows an input exactly equal to 0; that variant is not settled here (NOTE.md, section 1).

**Author:** Cyrus White (whiteshade15). **Read first:** [NOTE.md](NOTE.md).

> **AI disclosure.** The proof, the programs and the texts were produced by an AI assistant (Claude, by Anthropic) at the author's request, and re-checked by separate instances of the same assistant acting as reviewers. No human has checked the proof or refereed this work.

## Result

| neurons | antichains | realizable | realizable by a bounded network without ties |
|---|---|---|---|
| 3 | 9 | **7** | 5 |
| 4 | 29 | **18** | 15 |
| 5 | 209 | **60** | 56 |

Everything is counted up to a permutation of the neurons. The antichains are those made of nonempty sets, and the empty family is included. A network is bounded if I − W is strictly copositive; "ties" are defined in NOTE.md, section 2. The third column is proved in Lean: the impossibility rules, the example networks, the completeness of the lists and the absence of duplicates. The second and fourth columns are **not** in Lean; they rest on `verify.py` and, for the fourth, on a written proof in NOTE.md.

To our knowledge the complete lists are new, but many of the families were known: Curto and Morrison show that the maximal cliques of any graph can be realized, which gives 4, 11 and 34 of the families above. **Several early papers on closely related questions could not be read** (among them Vickers and Cannings 1988, Cannings and Vickers 1988, and Cannings, Tyrer and Vickers, "Routes to polymorphism"), so more of this may be known. See NOTE.md, section 5.

## The lists

`realizations.txt` has one line per family: number of neurons; `B` (bounded network) or `U` (unbounded); the supports, separated by commas (`12,34` means {1,2} and {3,4}); an integer D; the integers C₁₂, C₁₃, …, C₁ₙ, C₂₃, …. The network is W_ij = C_ij/D − 1 for i ≠ j, W_ii = 0, with input 1.

The lists are also written in full in `lean/SymNets/Statement.lean`, with neurons numbered from 0.

## Reproduce

Exact check in Python 3, standard library only, about one second:

```
python3 verify.py realizations.txt | diff - expected_output.txt
```

Lean proof (Lean 4.33.1, Mathlib v4.33.1):

```
cd lean
lake exe cache get
for f in Final Final5a Final5b Final5c Final5e Final5f Final5g Final5d Main Statement; do lake build SymNets.$f; done
```

This takes about six minutes on four cores and at most 10 GB of memory. A plain `lake build` runs several files at once and needs more memory. The build prints the axioms used: `propext`, `Classical.choice` and `Quot.sound` only.

## Files

- `NOTE.md`: statement, rules, what is and is not in Lean, earlier work.
- `verify.py`, `expected_output.txt`: exact check of the three columns, taking the seven rules and the proposition of NOTE.md as proved.
- `lean/SymNets/Statement.lean`: the result in plain form. Start here to see what Lean proves.
- `lean/SymNets/Basic.lean`, `Rules.lean`, `Rule2ii.lean`, `Planar.lean`, `Five.lean`, `FiveB.lean`: definitions and the seven rules.
- `lean/SymNets/Relabel.lean`, `Search.lean`, `Cert.lean`: permutations, finite search, certificates.
- `lean/SymNets/Data3.lean`, `Data4.lean`, `Data5.lean`: data written by `lean/gen.py`, which Lean does not trust. To write them again, from `lean`: `python3 gen.py ../realizations.txt`.
- `lean/SymNets/Final*.lean`, `Main.lean`: assembly.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).

Corrections and pointers to earlier work are welcome: please open an issue.
