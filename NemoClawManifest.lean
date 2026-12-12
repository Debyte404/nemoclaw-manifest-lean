-- SPDX-FileCopyrightText: Copyright (c) 2026 Debyte404
-- SPDX-License-Identifier: Apache-2.0
--
-- File/directory conflict detection in a model snapshot manifest.
--
-- `Manifest::validate` (crates/nemoclaw-runtime/src/snapshot/mod.rs) rejects a
-- manifest in which one listed file path is a directory containing another:
--
--   Conflict S := ∃ a ∈ S, ∃ b ∈ S, (a ++ "/") is a prefix of b
--
-- The obvious implementation compares every pair of paths:
--
--   for name in &seen {
--       seen.iter().any(|other| other.starts_with(&format!("{name}/")))
--   }
--
-- which is O(n²) comparisons and O(n²) temporary allocations. The names are
-- already sorted in the BTreeSet, so the code instead finds the first name at
-- or after `name + "/"` and checks whether it starts with that prefix:
--
--   for name in &seen {
--       let prefix = format!("{name}/");
--       seen.range(prefix.as_str()..)
--           .next()
--           .is_some_and(|other| other.starts_with(prefix.as_str()))
--   }
--
-- That is one binary search per name; the first name at or after the prefix is
-- the only one that needs checking: if it does not start with the prefix, no
-- later name does. This file proves the check and the predicate are
-- equivalent:
--
--   find?_prefix : a sorted set's first name at or after p starts with p,
--                  whenever any name starts with p
--   rangeScan_iff : the code's scan returns true exactly when Conflict holds
--
-- Paths are modelled as lists of characters. Rust compares `str` byte by byte
-- and Lean compares characters by code point; for valid UTF-8 both orders
-- agree, so the refinement is the standard encoding correspondence. The
-- conflict scan itself runs after the parser has rejected empty segments,
-- backslashes, and NUL, but the equivalence below holds for every string set;
-- the parser invariant is not needed for correctness.

namespace NemoClaw.Manifest

abbrev P := List Char

/-- The base predicate: some listed name lies inside a directory named by another. -/
def Conflict (S : List P) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ++ ['/'] <+: b

/-- If `p ≤ y` but `p` is not a prefix of `y`, then every `c` that extends `p` is
strictly inside the interval below `y`. This is the first-difference argument:
the first differing character of `y` is larger than `p`'s, and every extension
of `p` agrees with `p` there. -/
theorem lt_of_le_not_prefix {p y c : P}
    (hle : p ≤ y) (hnp : ¬ p <+: y) (hc : p <+: c) : c < y := by
  rw [List.le_iff_exists] at hle
  rcases hle with htake | ⟨i, hi_p, hi_y, hsame, hlt⟩
  · exact absurd (List.prefix_iff_eq_take.mpr htake) hnp
  · rw [List.lt_iff_exists]
    right
    refine ⟨i, Nat.lt_of_lt_of_le hi_p hc.length_le, hi_y, ?_⟩
    constructor
    · intro j hj
      exact (hc.getElem (Nat.lt_trans hj hi_p)).symm.trans (hsame j hj)
    · rw [← hc.getElem hi_p]
      exact hlt

/-- The first name at or after `p` starts with `p` whenever any name starts
with `p`. `find?` returns the first candidate; a later candidate would be
preceded by a prefix of `p`, and a candidate after it would have to be below
itself by the previous lemma. -/
theorem find?_prefix {S : List P} (hs : S.Pairwise (· ≤ ·)) {p : P}
    (hex : ∃ b ∈ S, p <+: b) :
    ∃ y, List.find? (fun x => decide (p ≤ x)) S = some y ∧ p <+: y := by
  obtain ⟨c, hcS, hpc⟩ := hex
  have hc_le : p ≤ c := hpc.le
  cases h : List.find? (fun x => decide (p ≤ x)) S with
  | none =>
    exfalso
    have hnot := (List.find?_eq_none.mp h) c hcS
    simp [hc_le] at hnot
  | some y =>
    refine ⟨y, rfl, ?_⟩
    have hy_le : p ≤ y := by
      simpa using List.find?_some h
    by_cases hyp : p <+: y
    · exact hyp
    · exfalso
      have hcy : c < y := lt_of_le_not_prefix hy_le hyp hpc
      obtain ⟨_, as, bs, hS, hnot⟩ := List.find?_eq_some_iff_append.mp h
      have hc : c ∈ as ++ y :: bs := by
        rw [← hS]
        exact hcS
      rw [List.mem_append] at hc
      rcases hc with hc_as | hc_ybs
      · have hfalse := hnot c hc_as
        simp [hc_le] at hfalse
      · rw [List.mem_cons] at hc_ybs
        rcases hc_ybs with rfl | hc_bs
        · exact hyp hpc
        · have hpair : List.Pairwise (· ≤ ·) (as ++ y :: bs) := by
            rw [← hS]
            exact hs
          rw [List.pairwise_append] at hpair
          have hyc : y ≤ c := by
            have htail : List.Pairwise (· ≤ ·) (y :: bs) := hpair.2.1
            rw [List.pairwise_cons] at htail
            exact htail.1 c hc_bs
          exact hyc hcy

/-- The code's check: for each name, look up the first name at or after
`name ++ "/"`, and accept the pair when it starts with that prefix. -/
def rangeScan (S : List P) : Bool :=
  S.any fun a =>
    match List.find? (fun x => decide (a ++ ['/'] ≤ x)) S with
    | some b => decide (a ++ ['/'] <+: b)
    | none => false

theorem rangeScan_iff {S : List P} (hs : S.Pairwise (· ≤ ·)) :
    rangeScan S = true ↔ Conflict S := by
  constructor
  · intro h
    rw [rangeScan, List.any_eq_true] at h
    rcases h with ⟨a, haS, hcheck⟩
    cases hfind : List.find? (fun x => decide (a ++ ['/'] ≤ x)) S with
    | none => simp [hfind] at hcheck
    | some b =>
      simp [hfind] at hcheck
      have hp : a ++ ['/'] <+: b := hcheck
      obtain ⟨_, _, _, hS, _⟩ := List.find?_eq_some_iff_append.mp hfind
      refine ⟨a, haS, b, ?_, hp⟩
      rw [hS]
      simp
  · rintro ⟨a, haS, b, hbS, hp⟩
    rw [rangeScan, List.any_eq_true]
    refine ⟨a, haS, ?_⟩
    obtain ⟨y, hfind, hyp⟩ := find?_prefix hs ⟨b, hbS, hp⟩
    simp [hfind, hyp]

end NemoClaw.Manifest
