# Undecidability of the Alternating Parity Index on Full Binary Trees

Qian Peng and Peiwei Wu  
December 30, 2026 | Version 1.0.1 | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)  
Correspondence goes to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Repository](https://github.com/zxcipo753/undecidability-alternating-parity-index-infinite-trees)

## Result

Fix a finite interval of at least three consecutive priorities, for example
`[0,2]` under maximum-even acceptance. Given a nondeterministic parity
automaton on full infinite ordered binary trees over two letters, the
problem of equivalent alternating recognition in that interval is
recursively enumerable complete under computable many-one reductions.

The preprint also treats a family on which the minimum is three or four
priorities with either starting parity allowed, and the dependency-sensitive
modal mu-calculus index with left and right successors named separately.

## Reading the proof

| Sections | Argument |
| --- | --- |
| 1-3 | Problem, game strictness, simultaneous game bits, effective presentations and the enumeration upper bound |
| 4-6 | Regular word invariants, partition, separation by one test and covers with prescribed union |
| 7-9 | Predictions, common certificates, total decoding, completeness and the one-priority distinction |
| 10 | Modal evaluation games and elimination of simultaneous fixed points |
| 11 | Scope of the companion tests |

The construction needs no halting bound or supplied cover. It has no
dependency on the nondeterministic output index problem studied in the
[separate preprint](https://doi.org/10.5281/zenodo.25762744).

## Build

The manuscript and its bibliography are contained in `main.tex`.
Run the following from the repository root with Tectonic installed.

```sh
tectonic main.tex
```

This produces `main.pdf`. The first run may download standard TeX resources.

## Reproduce the finite checks

Use Python 3 with assertions enabled. The script uses only the standard
library. The core suite runs with

```sh
OMP_NUM_THREADS=1 python3 -I -B verify.py --core
```

The default suite also runs supplementary checks. The second command
adds 1,000,188 three-position forecast cases to that suite.

```sh
OMP_NUM_THREADS=1 python3 -I -B verify.py
OMP_NUM_THREADS=1 python3 -I -B verify.py --exhaustive
```

A successful run ends with `PASS` and exit code 0. The core checks include
129,881 assignments to colored exits of sampled blocks, 3,896 explicit
strategy tables and 314 combined games. The verifier checks the 144
profile pairs and 170 seeded cases separately. It also checks that
at least one reachable side has different observations at two addresses.

The supplementary cyclic piece tests count samples with a directed
cycle inside a block and, separately, those with a cycle reachable
from a block entry using only internal moves.

These finite regressions do not constitute a formal proof of
undecidability. The proof for arbitrary machines and infinite trees
is in the manuscript.

## Citation

`CITATION.cff` describes the software release. `.zenodo.json` describes
the preprint for archival deposit.
