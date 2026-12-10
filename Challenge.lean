/-
Copyright 2025 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes
Generated and checked by AI systems.

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The definitions `k` and `S` (with their docstrings) are copied from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean`, blob
`4ea43f60270f6f8802bd3a668d1bb66eb4b278e1`, Apache 2.0). Local additions and
modifications in this file place them under `module` / `namespace CurlingNumberPartial`
and add `IsPow`, `word`, `promotedWord`, `CurlingNumberConjecture`, and the 14
compared theorem statements.
-/
module

public import Mathlib

set_option autoImplicit false

/-!
# Partial results on the curling number conjecture: challenge

The curling number `k` and the curling sequence `S` (verbatim from the
formal-conjectures statement of Chaffin and Sloane's conjecture,
arXiv:0912.2382), the vocabulary `IsPow`, `word`, `promotedWord`, the open
conjecture `CurlingNumberConjecture` (stated, not assumed), and the 14
compared theorems with `sorry` proofs.
-/

@[expose] public section

namespace CurlingNumberPartial

/--
The curling number

Let $S$ be a finite nonempty sequence of integers. By grouping adjacent terms, it is always possible
to write it as $S = X Y Y . . . Y = X Y^k$, where $X$ and $Y$ are sequences of integers and $Y$ is nonempty
($X$ is allowed to be the empty sequence $∅$). There may be several ways to do this: choose the one
that maximizes the value of $k$: this $k$ is the curling number of $S$, denoted by $k S$.
-/
noncomputable def k (S : List ℤ) : ℕ :=
  sSup {k : ℕ | ∃ X Y : List ℤ, Y ≠ [] ∧ S = X ++ (List.replicate k Y).flatten}

/--
One starts with any initial
sequence of integers $S₀$, and extends it by repeatedly appending the curling number of the current
sequence.
-/
noncomputable def S (S₀ : List ℤ) (n : ℕ) : List ℤ :=
  match n with
  | 0 => S₀
  | n + 1 => (S S₀ n) ++ [Int.ofNat (k (S S₀ n))]

/-- `IsPow x n p m`: the length-`n` prefix `x 0, ..., x (n-1)` of the sequence `x`
ends in an `m`-th power of a block of length `p ≥ 1`. -/
def IsPow {α : Type*} (x : ℕ → α) (n p m : ℕ) : Prop :=
  0 < p ∧ m * p ≤ n ∧ ∀ i, i < n → n + p ≤ i + m * p → x i = x (i - p)

/-- The curling orbit of `L` read as one infinite sequence: entry `i` (from `0`)
of `S L (i+1)`, which has length `L.length + i + 1 > i`, so the default `0` is
never used. -/
noncomputable def word (L : List ℤ) (i : ℕ) : ℤ :=
  (S L (i+1)).getD i 0

/-- The curling sequence started from the empty word in which every appended
value is raised to at least `a`. -/
noncomputable def promotedWord (a : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => let V := promotedWord a n
           V ++ [((max a (k V) : ℕ) : ℤ)]

/-- The curling number conjecture (Chaffin and Sloane, arXiv:0912.2382,
Conjecture 1): every curling sequence started from a nonempty finite
sequence of integers eventually reaches curling number `1`. It is open. -/
def CurlingNumberConjecture : Prop :=
  ∀ S₀ : List ℤ, S₀ ≠ [] → ∃ m, k (S S₀ m) = 1

/-- In every nonempty integer orbit that never reaches curling number one, the
word `2,2,2,3,2,2,2` is a suffix of arbitrarily late states. -/
theorem recurrent_2223222 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    ∀ B, ∃ t ≥ B, [2,2,2,3,2,2,2] <:+ S L t := by
  sorry

/-- In every nonempty integer orbit that never reaches curling number one, the
word `2,2,2,3,2,2,2,3,2` is a suffix of arbitrarily late states. -/
theorem recurrent_222322232 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    ∀ B, ∃ t ≥ B, [2,2,2,3,2,2,2,3,2] <:+ S L t := by
  sorry

/-- Every nonempty integer seed that does not contain `2,3,2,2,2,3` as a
contiguous factor eventually reaches curling number one. -/
theorem reaches_one_of_missing_232223_int (L : List ℤ) (hL : L ≠ [])
    (omits : ¬ [2,3,2,2,2,3] <:+: L) : ∃ n, k (S L n) = 1 := by
  sorry

/-- Every nonempty seed with all entries in `{2, 3}` that does not contain
`3,2,2,2,3` as a contiguous factor eventually reaches curling number one. -/
theorem reaches_one_of_missing_32223 (L : List ℤ) (hL : L ≠ [])
    (binary : ∀ x ∈ L, x = 2 ∨ x = 3) (omits : ¬ [3,2,2,2,3] <:+: L) :
    ∃ n, k (S L n) = 1 := by
  sorry

/-- Every nonempty integer seed that does not contain `2,2,2,3` as a
contiguous factor eventually reaches curling number one. -/
theorem reaches_one_of_missing_three_twos_then_three (L : List ℤ) (hL : L ≠ [])
    (omits : ¬ [2,2,2,3] <:+: L) : ∃ t, k (S L t) = 1 := by
  sorry

/-- Every nonempty integer seed that does not contain `2,3` as a contiguous
factor eventually reaches curling number one. -/
theorem reaches_one_of_no_adjacent_two_three (L : List ℤ) (hL : L ≠ [])
    (omits : ¬ [2,3] <:+: L) : ∃ n, k (S L n) = 1 := by
  sorry

/-- If the seed contains no two values `x` and `x + 1` with `x ≥ 2`, the
orbit eventually reaches curling number one. -/
theorem curling_number_conjecture_of_no_consecutive_large_values
    (S₀ : List ℤ) (h : S₀ ≠ []) (hgap : ∀ x ∈ S₀, 2 ≤ x → x + 1 ∉ S₀) :
    ∃ m, k (S S₀ m) = 1 := by
  sorry

/-- Equivalent by contraposition to a constraint on any nonempty integer orbit
that never reaches curling number one: in every such orbit, arbitrarily late
states have no terminal square of nonempty root length at most `13`. Written as
an implication, if from some stage `B` onward every state `S L t` with no
earlier or current curling number `1` (`∀ i ≤ t, k (S L i) ≠ 1`) ends in a
square `Q ++ Q` with `Q` nonempty and `Q.length ≤ 13`, then `L` reaches `1`.
(For any seed that already reaches `1`, the guard activates only on the finite
prefix strictly before the first `1`, so the premise holds automatically for
every `B` past that stage.) -/
theorem reaches_one_of_eventual_squares_thirteen (L : List ℤ) (ne : L ≠ [])
    (bounded : ∃ B, ∀ t ≥ B, (∀ i ≤ t, k (S L i) ≠ 1) →
      ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q ++ Q <:+ S L t) :
    ∃ t, k (S L t) = 1 := by
  sorry

/-- Equivalent by contraposition to a constraint on any nonempty integer orbit
that never reaches curling number one: for every bound `P`, arbitrarily late
states of curling number `3` in such an orbit have every terminal cube root of
length strictly greater than `P`. Written as an implication, if from some stage
`N` onward every state `S L n` with `k (S L n) = 3` and no earlier curling
number `1` (`∀ t < n, k (S L t) ≠ 1`) ends in a cube `Y ++ Y ++ Y` with `Y`
nonempty and `Y.length ≤ P`, then `L` reaches `1`. (For any seed that already
reaches `1`, the guard activates only on the finite prefix up to the first `1`,
so the premise holds automatically for every `N` past that stage.) -/
theorem reaches_one_of_bounded_exact_three_periods (L : List ℤ) (hne : L ≠ [])
    (N P : ℕ) (bounded : ∀ n ≥ N, k (S L n) = 3 → (∀ t < n, k (S L t) ≠ 1) →
      ∃ Y : List ℤ, Y ≠ [] ∧ Y.length ≤ P ∧ (Y ++ Y ++ Y) <:+ S L n) :
    ∃ n, k (S L n) = 1 := by
  sorry

/-- After any stage `n` with curling number below `3` (with no restriction on
`W.length`), if every later curling number up to stage `m` is at most `4`, then
every terminal fourth power of `S W m` has root length at most `85`. Derivable
from the level-3 sequence of van de Bult et al. (arXiv:math/0602498, §§3, 4.6). -/
theorem fourth_power_root_le_eighty_five {W X Y : List ℤ} {n m : ℕ}
    (hl : k (S W n) < 3) (hnm : n < m)
    (hb : ∀ j, n < j → j ≤ m → k (S W j) ≤ 4)
    (hp : S W m = X ++ (List.replicate 4 Y).flatten) : Y.length ≤ 85 := by
  sorry

/-- In any run of 42 consecutive curling numbers in `{2, 3}`, the orbit
first departs from the order-two promoted word at an offset `i < 41`, where
it emits 3, and every terminal cube at that stage has root length greater
than `i / 3`. -/
theorem binary_run_has_crossing_cube {W : List ℤ} (j : ℕ)
    (hb : ∀ i ≤ 41, 2 ≤ k (S W (j+i)) ∧ k (S W (j+i)) ≤ 3) :
    ∃ i < 41, S W (j+i) = S W j ++ promotedWord 2 i ∧
      max 2 (k (promotedWord 2 i)) = 2 ∧ k (S W (j+i)) = 3 ∧
      ∀ X Y : List ℤ, Y ≠ [] → S W (j+i) = X ++ (List.replicate 3 Y).flatten →
        i < 3*Y.length := by
  sorry

/-- Two orbits, each immediately after any stage with curling number below
`a ≥ 1` (with no restriction on `A.length` or `B.length`), produce the same
curling numbers for as long as both stay at least `a`. Derivable by adapting
van de Bult et al. (arXiv:math/0602498, §3, Lemma 3 and Theorem 4). -/
theorem high_excursions_agree (A B : List ℤ) (n m a t : ℕ)
    (ha : 1 ≤ a) (hla : k (S A n) < a) (hlb : k (S B m) < a)
    (hA : ∀ i < t, a ≤ k (S A (n+1+i)))
    (hB : ∀ i < t, a ≤ k (S B (m+1+i))) :
    ∀ i < t, k (S A (n+1+i)) = k (S B (m+1+i)) := by
  sorry

/-- At a first terminal cube of minimal period `p` (where every earlier
cube-bearing stage has minimum terminal cube period at most `B`, and
`L.length ≤ B < p`), where `S L m = A ++ Y ++ Y ++ Y` with `Y.length = p` and
the curling number is 3: if the orbit of the bare cube `Y ++ Y ++ Y` reaches
one after `t` steps with `t + 6 B ≤ 3 p + 2`, then the full orbit reaches one
after the same `t` further steps. -/
theorem reaches_one_from_record_root {L A Y : List ℤ} {m p B t : ℕ}
    (hL : L ≠ []) (hs : L.length ≤ B) (hp : B < p) (now : k (S L m) = 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (hlen : Y.length = p) (hw : S L m = A ++ (List.replicate 3 Y).flatten)
    (horizon : t+6*B ≤ 3*p+2) (bare : k (S (List.replicate 3 Y).flatten t) = 1) :
    k (S L (m+t)) = 1 := by
  sorry

/-- At a first terminal cube of minimal period `p` with `L.length ≤ B < p ≤ m`
(where every earlier cube-bearing stage has minimum terminal cube period at
most `B`), curling number 3 now and 2 one period earlier, the next state
reaches one exactly when its last `2 p` entries have curling number one. -/
theorem reaches_one_after_cube_record_iff {L : List ℤ} {m p B : ℕ} (hL : L ≠ [])
    (hseed : L.length ≤ B) (hbig : B < p) (hstage : p ≤ m)
    (record : IsPow (word L) (L.length+m) p 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (now : k (S L m) = 3) (before : k (S L (m-p)) = 2) :
    k (S L (m+1)) = 1 ↔
      k ((S L (m+1)).drop ((S L (m+1)).length - 2*p)) = 1 := by
  sorry

end CurlingNumberPartial
