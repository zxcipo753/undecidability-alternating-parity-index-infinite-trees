# Undecidability of the Alternating Parity Index on Full Binary Trees

Qian Peng and Peiwei Wu  
December 30, 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)  
Corresponding author Qian Peng · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Zenodo, all versions](https://doi.org/10.5281/zenodo.25770137) · [Repository](https://github.com/zxcipo753/undecidability-alternating-parity-index-infinite-trees)

## Result

Fix a finite interval of at least three consecutive priorities, for example
`[0,2]` under maximum-even acceptance. Given a nondeterministic parity
automaton on full infinite ordered binary trees over two letters,
deciding whether an equivalent alternating automaton can use that
interval is complete for the recursively enumerable sets under computable
many-one reductions. The target has no prescribed state bound.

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

For any fixed 3 ≤ n < m, an ordinary presentation with n priorities
and a positive presentation with m priorities can be supplied together.
The ordinary minimum is n. The positive minimum is n or m, and it is
undecidable which value occurs. These minima also hold when the cost
is the maximum number of priorities in one strongly connected component.

For the modal μ-calculus the index is a single interval shared by all
binders, subject to the dependency inequalities. In Corollary 9.2 the minimum longest alternating dependency chain has n blocks
in both cases. The common-interval result extends to a single accessibility
relation without proposition letters, including equivalence over
finite structures of outdegree at most two. Dead ends are allowed.
At outdegree at most one, both two-priority intervals suffice for
ordinary recognition and for positive recognition of monotone properties.
With one proposition letter the positive
definability problem is again complete for every fixed interval
of width at least three, including on finite structures of outdegree
at most two. The arbitrary gap of Theorem 9.4 carries over to all
four model classes, also for alternating blocks on a dependency chain.

## Reading the proof

| Sections | Argument |
| --- | --- |
| 1–3 | The index, game strictness, common game markers, effective presentations and the enumeration upper bound |
| 4–6 | Regular word invariants, partition, separation, prescribed union and an antichain bound for separators |
| 7–9 | Predictions, shared certificates, total decoding, the one-priority gap and arbitrary gaps for positive recognition |
| 10 | Named successors, modal evaluation games and elimination of simultaneous fixed points |
| 11 | Several realizations of a direction, a single relation, and the finite and bounded-outdegree cases with zero or one proposition letter |
| 12 | Scope of the finite checks |

The reduction uses neither a halting bound nor a supplied cover.
The link to [nondeterministic index feasibility](https://doi.org/10.5281/zenodo.25776852)
in Section 3 concerns the two-priority case only. The proof for three
or more priorities is independent of that result.

## Lean 4 formalization

The v1.2.2 companion `alternating-parity-index-lean4-e2e-v122.tar.gz` contains
the proofs of the Main Theorem, the seventeen numbered results and
Facts 3.1, 4.2 and 5.2. Theorem 9.4 and Corollary 11.3 cover every
pair of widths 3 ≤ n < m. The Section 3 observation about two priorities
takes the nondeterministic Büchi decision procedure as an argument.
None of these results depends on that argument.

Extract the archive into an empty directory. From that directory run
one of the following commands. The first looks for the paper at
`../upstream_ref/main.tex` and then `../upstream/main.tex`. The second
uses a manuscript placed directly in the parent directory.

```sh
python3 -IB verify_bundle.py
python3 -IB verify_bundle.py ../main.tex
```

The verifier accepts the original v1.2.1 build reference and the
v1.2.2 manuscript. Only the Formalization section differs. It checks
the archived evidence, source hashes and statement inventory offline.
It does not run a new kernel check. See `SCOPE.md` in the archive
for the mathematical correspondence and `SHA256SUMS` for its file list.

## Build and reproduce

The bibliography is included in `main.tex`. With Tectonic installed,
run the following in the directory containing the source to produce
`main.pdf`.

```sh
tectonic main.tex
```

The finite checks use Python 3 and its standard library with assertions
enabled. Its checks use Python `assert`, so leave optimization off.
Run the default suite with

```sh
python3 verify.py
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
of a two-block coding. For the exposed subsets the script checks fixed tags,
common lower bounds and strict inclusion in certificate projections.
The general proofs are in the manuscript.

`CITATION.cff` describes the companion software and gives the preferred
citation for the paper. The preprint metadata
are in `.zenodo.json`.
