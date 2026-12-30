# Algebraic functoriality for classical groups: Lean formalisation

This repository contains the Lean 4 formalisation that accompanies the paper

> D. Bhattacharjee, *Proof of Algebraic Functoriality for Classical Groups*, alphaXiv (2026),
> [doi:10.83249/2r9c-rs12](https://doi.org/10.83249/2r9c-rs12).
> Paper page: [alphaxiv.org/abs/2612.proof-algebraic-functoriality-classical-groups](https://www.alphaxiv.org/abs/2612.proof-algebraic-functoriality-classical-groups)

The paper proves weak Langlands functoriality for L-homomorphisms between quasi-split
classical groups (products of restrictions of scalars of general linear groups, symplectic
groups, split odd orthogonal groups, quasi-split even orthogonal groups and quasi-split
unitary groups) over a number field, for every L-algebraic automorphic representation.
The formalisation covers the linear algebra and the bookkeeping of the proof, and its
logical structure; the analytic inputs (trace formula, Eisenstein series, Satake
isomorphism) are not available in Mathlib and are treated in the paper.

## Contents

| File | Content | Paper |
|---|---|---|
| `LanglandsProgramme/Sign.lean` | The sign of an invariant form is unchanged by rescaling; no nonzero form is both symmetric and alternating | Lemma on the sign of a conjugate self-dual module |
| `LanglandsProgramme/Hyperbolic.lean` | The hyperbolic form on `W × W^∨` is nondegenerate, `ε`-symmetric and invariant under every representation | Lemma on hyperbolic modules |
| `LanglandsProgramme/EvenDim.lean` | A skew-symmetric invertible matrix has even size | Decomposition theorem: wrong-sign summands have even multiplicity |
| `LanglandsProgramme/Orthonormal.lean` | Orthonormal bases of nondegenerate symmetric forms over algebraically closed fields; hyperbolic pairs; the Witt count | Decomposition theorem: multiplicity spaces |
| `LanglandsProgramme/Parity.lean` | Weights of `Sym^{b-1}`: symmetry, the zero weight occurs iff `b` is odd, pairing, dimension count | Construction of Galois parameters |
| `LanglandsProgramme/Skeleton.lean` | From construction, composition and descent (named hypotheses) to the existence of weak lifts and the automorphy of parameters | Main theorem and corollary on Galois parameters |
| `Axioms.lean` | `#print axioms` for the main statements | |

## Building

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

Toolchain: `leanprover/lean4:v4.34.1`; Mathlib revision pinned in `lakefile.toml`.

## Axioms

Every theorem depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry` and no additional axiom.

## Cited inputs

The theorems on general linear groups that the paper takes from the Lean library
[anaxia-research/gln](https://github.com/anaxia-research/gln), and the endoscopic
classification of Arthur and Mok, enter the formal development only through the named
hypotheses of `Skeleton.lean`.

## Contact

Corresponding author: Deep Bhattacharjee (deepbhattacharya1210@gmail.com, itsdeep@live.com).
Questions about the repositories at [github.com/anaxia-research](https://github.com/anaxia-research): egspl@proton.me.
