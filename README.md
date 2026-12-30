# Undecidability of the Alternating Parity Index on Full Binary Trees

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 30, 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

v1.1.1 · [Zenodo, all versions](https://doi.org/10.5281/zenodo.25770137) · [Previous preprint, v1.1.0](https://doi.org/10.5281/zenodo.25776900) · [Repository](https://github.com/zxcipo753/undecidability-alternating-parity-index-infinite-trees)

## Result

Fix a finite interval of at least three consecutive priorities, for example
`[0,2]` under maximum-even acceptance. Given a nondeterministic parity
automaton on full infinite ordered binary trees over two letters,
deciding whether an equivalent alternating automaton can use that
interval is complete for the recursively enumerable sets under computable
many-one reductions. There is no bound on the number of states.

For each n ≥ 3, the construction gives alternating presentations in
both `[0,n]` and `[1,n+1]`. The least number of priorities, allowing
either starting parity, is n or n+1. It is undecidable which suffices.
The two presentation bounds apply before conversion to nondeterministic
input.

For increasing languages over `0 < 1` already given by an alternating
test in a fixed interval, deciding whether an equivalent test can
read the letter only positively in that interval is also complete
for the recursively enumerable sets whenever the interval has at
least three priorities. With one or two priorities a positive test
in the same interval always exists.

For the modal μ-calculus the index is a single interval shared by all
binders, subject to the dependency inequalities. On the binary-tree
family the minimum longest alternating dependency chain has n blocks
in both cases. The common-interval result extends to a single accessibility
relation without proposition letters, including equivalence over
finite structures of outdegree at most two. Dead ends are allowed.
At outdegree at most one, both two-priority intervals suffice for
ordinary recognition. With one proposition letter the positive
definability problem is again complete for every fixed interval
of width at least three, including on finite structures of outdegree
at most two.

## Reading the proof

| Sections | Argument |
| --- | --- |
| 1–3 | The index, game strictness, common game markers, effective presentations and the enumeration upper bound |
| 4–6 | Regular word invariants, partition, separation, prescribed union and an antichain bound for separators |
| 7–9 | Predictions, shared certificates, total decoding, the one-priority gap and positive recognition |
| 10 | Named successors, modal evaluation games and elimination of simultaneous fixed points |
| 11 | Several realizations of a direction, a single relation, and the finite and bounded-outdegree cases with zero or one proposition letter |
| 12 | Scope of the finite checks |

The reduction uses neither a halting bound nor a supplied cover.
The link to [nondeterministic index feasibility](https://doi.org/10.5281/zenodo.25762744)
in Section 3 concerns the two-priority case only. The proof for three
or more priorities is independent of that result.

## Stage 1 of the Lean 4 formalization

`Index-lean4-stage1-v111.tar.gz` contains the sources and verification
records. Lean proves Lemmas 2.1, 2.2, 7.1 and 7.2, Proposition 10.1
and Facts 4.2 and 5.2. These account for five of fifteen numbered
results and two of three facts. The forecast lemma uses at least
three priorities.

The proofs give the index gaps for individual machines. The Main
Theorem is open in Lean. In particular, the effective reduction to
nondeterministic automata, determinization, the enumeration argument
and the extension from canonical encodings to the full serial and
finite-model results remain incomplete. See `SCOPE.md` in the archive
for the status of each statement.

## Build and reproduce

The bibliography is included in `main.tex`. With Tectonic installed,
run the following in the directory containing the source to produce
`main.pdf`.

```sh
tectonic main.tex
```

The finite checks use Python 3 and its standard library with assertions
enabled. Run the default suite with

```sh
python3 -B -W error verify.py
```

A successful run ends with `PASS` and exit status zero. The optional
`--core` flag selects the construction tests. The optional
`--exhaustive` flag adds an enumeration for the three-position
forecast model only.

The script compares finite game solvers, checks selected encodings
and tests the prediction, certificate and modal constructions on small
instances. For modal branching it compares enumeration of markings
with games in which the direction and the successor are chosen
separately. Other local checks cover visible bits and monotonicity
of a two-block coding. The proofs about all machines, infinite trees and arbitrary
structures are in the manuscript.

`CITATION.cff` describes the companion software. The preprint metadata
are in `.zenodo.json`.
