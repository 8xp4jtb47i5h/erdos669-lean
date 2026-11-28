# Erdős Problem 669: the counting bound, in Lean 4

Let `F_k(n)` be the largest number of lines through at least `k` of `n` points in the plane
([Erdős Problem 669](https://www.erdosproblems.com/669)). This repository proves two statements
of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/669.lean`):

- `Erdos669.erdos_669.variants.upper_bound`: `F_k(n) ≤ C(n,2) / C(k,2)` for `k ≥ 2`;
- `Erdos669.erdos_669.variants.limit_le`: if `F_k(n) / n²` tends to `L`, then
  `L ≤ 1 / (k (k − 1))`.

## The proof

1. Two distinct points of a line span that line (`affineSpan_pair_eq`, by comparing the
   one-dimensional directions).
2. So the lines through at least `k` points of an `n`-point set `S` carry pairwise disjoint sets of
   ordered pairs of distinct points of `S`. Each set has at least `k (k − 1)` elements, and all of
   them lie among the `n (n − 1)` such pairs (`card_mul_le`).
3. Dividing gives the bound for every configuration, hence for the supremum `F_k(n)`. The bound on
   the limit follows from `F_k(n) / n² ≤ 1 / (k (k − 1))` for `n ≥ 1`.

## Repository map

- `Challenge.lean`: the definitions and statements, copied verbatim from Formal Conjectures. This
  is the file to audit.
- `Solution.lean`: the same declarations, proved.
- `E669/Defs.lean`: the same definitions, for the proof development.
- `E669/Proof.lean`: the proof.
- `comparator.json`: the declarations that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The Lean code was written by an AI agent (Claude Opus 5.5, in Claude Code) under the direction of
the maintainer. It has been checked by the Lean kernel and Comparator, not reviewed line by line
by a human. See `formalization.yaml`.

## Licence

Apache License 2.0. See `LICENSE`.
