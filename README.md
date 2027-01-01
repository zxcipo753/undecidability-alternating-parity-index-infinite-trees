# Undecidability of the Alternating Parity Index on Full Binary Trees

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25770137
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25836883 (v1.2.2, 30 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/undecidability-alternating-parity-index-infinite-trees

## Mathematical Scope Summary

Formalizes RE-completeness of fixed-interval (`|J| >= 3`) alternating parity index definability on full ordered binary trees (`main_theorem`, `first_interval`, `alternating_complete`), width non-separability (`width_undecidable`), fixed-interval modal mu-calculus definability (`modal_index_all`, `positive_all`, distinct from minimum chain count), and positive-gap finite-model cost-frame reductions (`costframes`, `costframes_undecidable`, generalized to independent lower endpoints).

## Structure

- `Index/` and `Index.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `IndexChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `IndexChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `IndexSolution.lean`: solution module re-exporting `Index`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (8)

- `Index.Effective.Uniform.main_theorem`: RE-completeness for each fixed interval `J` with `|J| >= 3` on two-letter NPTA inputs.
- `Index.Effective.Uniform.first_interval`: Specialization of `main_theorem` to `J = [0, 2]`.
- `Index.Effective.Uniform.alternating_complete`: Extension to arbitrary alternating parity input automata (`|J| >= 3`).
- `Index.Effective.Uniform.width_undecidable`: Non-separability of two-automaton promised widths `n` vs `n+1` (`n >= 3`).
- `Index.SyntaxCode.modal_index_all`: Letter-free one-relation closed fixed-interval modal definability RE-completeness (`|J| >= 3`).
- `Index.SyntaxCode.positive_all`: Single-letter monotone modal yes-set RE-completeness and promise undecidability (`|J| >= 3`).
- `Index.OrderedGraph.costframes`: Computable blank-machine map into finite/general cost frames (widths/blocks `n` vs positive halting gap `n/m`, independent endpoints `3 <= n < m`).
- `Index.OrderedGraph.costframes_undecidable`: Non-separability of promised positive gap values (`n` vs `m`) on cost-frame pairs.

## Alignment & Exclusions

`IndexChallenge.lean` exports the 8 targets above; the remaining numbered lemmas, Facts 3.1/4.2/5.2, general lettered Theorem 11.1, explicit valid-output reductions 9.1-9.2, tree-positivity 9.3-9.4, and conditional Büchi inferences reside in `Index/` / `IndexSolution.lean`.

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion manuscript remains under CC BY 4.0 at Zenodo.
