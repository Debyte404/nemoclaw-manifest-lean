# NemoClaw manifest conflict detection: Lean 4 proof

This repository proves the file and directory conflict check in
`Manifest::validate` (`crates/nemoclaw-runtime/src/snapshot/mod.rs` in
[NVIDIA/NemoClaw](https://github.com/NVIDIA/NemoClaw)) can replace a pairwise
scan with one sorted-set range lookup without changing its answer.

## The change

A manifest lists file paths. It is rejected when one path names a directory
that another path lies inside:

```text
Conflict S := ∃ a ∈ S, ∃ b ∈ S, b starts with a ++ "/"
```

The current code compares every pair:

```rust
for name in &seen {
    seen.iter().any(|other| other.starts_with(&format!("{name}/")))
}
```

That is quadratic in the number of files and allocates a `String` per pair. The
names are already sorted in the `BTreeSet`, so the replacement finds the first
name at or after `name ++ "/"` and checks whether it starts with that prefix:

```rust
for name in &seen {
    let prefix = format!("{name}/");
    seen.range(prefix.as_str()..)
        .next()
        .is_some_and(|other| other.starts_with(prefix.as_str()))
}
```

One binary search per name. The first name at or after the prefix is the only
one that needs checking: if it does not start with the prefix, no later name
does.

## The proof

`NemoClawManifest.lean` models paths as lists of characters. Rust compares
`str` byte by byte and Lean compares characters by code point; for valid UTF-8
both orders agree, so this is the standard encoding refinement. The conflict
scan runs after the parser rejects empty segments, backslashes, and NUL, but
the equivalence below holds for every string set.

Theorems, with no `sorry`:

- `lt_of_le_not_prefix`: if `p ≤ y` and `p` is not a prefix of `y`, then every
  extension of `p` is strictly below `y`. This is the first-difference
  argument: the first differing character of `y` is larger than `p`'s, and
  every extension of `p` agrees with `p` there.
- `find?_prefix`: in a sorted set, the first name at or after `p` starts with
  `p` whenever any name starts with `p`.
- `rangeScan_iff`: the code's scan returns `true` exactly when the pairwise
  predicate holds.

The range lookup is the prefix-interval search of a trie (E. Fredkin, "Trie
Memory," *Communications of the ACM*, 1960): a sorted set's first element at or
after a prefix is the only element that needs checking.

## Build

```sh
lake build
lake env lean CheckAxioms.lean
```

Lean 4.36.0, no dependencies. `CheckAxioms.lean` prints the axioms each theorem
depends on; `sorryAx` must not appear.

## Scope

The proof covers the equivalence of the predicate and the scan, not the Rust
code, the UTF-8 encoding, or the surrounding validation. The range search uses
the `BTreeSet`'s sorted order; the proof assumes the sorted, duplicate-free set
the first validation loop builds.

## License and attribution

The proof is Copyright (c) 2026 Debyte404 and licensed under Apache-2.0. The NemoClaw code it
refers to is Copyright (c) 2026 NVIDIA CORPORATION & AFFILIATES and licensed under Apache-2.0.

