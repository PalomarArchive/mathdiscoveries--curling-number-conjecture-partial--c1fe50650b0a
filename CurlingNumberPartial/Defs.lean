/-
Copyright 2025 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The definitions `k` and `S` and the nine basic API theorems (`exponent_le_length`,
`bddAbove_exponents`, `k_le_length`, `one_le_k`, `k_attained`, `S_length`,
`S_ne_nil`, `k_singleton`, `curling_number_conjecture_singleton`) are copied
and adapted from `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean`, blob
`4ea43f60270f6f8802bd3a668d1bb66eb4b278e1`, Apache 2.0). Local additions and
modifications in this file place them under `module` / `namespace CurlingNumberPartial`
and add `CurlingNumberConjecture` and `promotedWord`.
-/
module

public import Mathlib

/-!
# Curling numbers: definitions

The curling number `k` and the curling sequence `S` are copied verbatim from
the formal-conjectures statement of Chaffin and Sloane's conjecture
(arXiv:0912.2382), together with their basic API lemmas.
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

/-- A nonempty suffix repeated $r$ times uses at least $r$ entries. -/
theorem exponent_le_length {L X Y : List ℤ} {r : ℕ} (hY : Y ≠ [])
    (hL : L = X ++ (List.replicate r Y).flatten) : r ≤ L.length := by
  have hlen := congrArg List.length hL
  simp at hlen
  have hpos : 1 ≤ Y.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hY)
  have hmul := Nat.mul_le_mul_left r hpos
  simp only [Nat.mul_one] at hmul
  omega

/-- The admissible repetition counts in the definition of $k(L)$ are bounded. -/
theorem bddAbove_exponents (L : List ℤ) :
    BddAbove {r : ℕ | ∃ X Y : List ℤ, Y ≠ [] ∧ L = X ++ (List.replicate r Y).flatten} := by
  refine ⟨L.length, ?_⟩
  rintro r ⟨X, Y, hY, hL⟩
  exact exponent_le_length hY hL

/-- The curling number cannot exceed the length of the sequence, including the empty case. -/
theorem k_le_length (L : List ℤ) : k L ≤ L.length := by
  apply csSup_le (show ∃ r : ℕ, ∃ X Y : List ℤ,
    Y ≠ [] ∧ L = X ++ (List.replicate r Y).flatten from ⟨0, L, [0], by simp, by simp⟩)
  rintro r ⟨X, Y, hY, hL⟩
  exact exponent_le_length hY hL

/-- Every nonempty sequence has curling number at least $1$. -/
theorem one_le_k {L : List ℤ} (hL : L ≠ []) : 1 ≤ k L := by
  exact le_csSup (bddAbove_exponents L) ⟨[], L, hL, by simp⟩

/-- A nonempty sequence has a suffix repeated exactly its curling number of times. -/
theorem k_attained {L : List ℤ} (hL : L ≠ []) :
    ∃ X Y : List ℤ, Y ≠ [] ∧ L = X ++ (List.replicate (k L) Y).flatten := by
  have hne : ({r : ℕ | ∃ X Y : List ℤ,
      Y ≠ [] ∧ L = X ++ (List.replicate r Y).flatten}).Nonempty :=
    ⟨1, [], L, hL, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_exponents L)

/--
One starts with any initial
sequence of integers $S₀$, and extends it by repeatedly appending the curling number of the current
sequence.
-/
noncomputable def S (S₀ : List ℤ) (n : ℕ) : List ℤ :=
  match n with
  | 0 => S₀
  | n + 1 => (S S₀ n) ++ [Int.ofNat (k (S S₀ n))]

/-- Each extension step appends exactly one integer. -/
theorem S_length (L : List ℤ) (n : ℕ) : (S L n).length = L.length + n := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp [S, ih, Nat.add_assoc]

/-- Extending a nonempty initial sequence preserves nonemptiness. -/
theorem S_ne_nil {L : List ℤ} (hL : L ≠ []) (n : ℕ) : S L n ≠ [] := by
  have hpos := List.length_pos_iff.mpr hL
  have hlen := S_length L n
  intro h
  simp only [h, List.length_nil] at hlen
  omega

/-- A one-term sequence has curling number $1$, regardless of the integer in it. -/
theorem k_singleton (a : ℤ) : k [a] = 1 := by
  have hle := k_le_length [a]
  have hge := one_le_k (by simp : [a] ≠ [])
  simp only [List.length_singleton] at hle
  omega

/-- The conjecture holds immediately for every one-term starting sequence. -/
theorem curling_number_conjecture_singleton (a : ℤ) : ∃ m, k (S [a] m) = 1 := by
  exact ⟨0, k_singleton a⟩

/-- The curling number conjecture (Chaffin and Sloane, arXiv:0912.2382,
Conjecture 1): every curling sequence started from a nonempty finite
sequence of integers eventually reaches curling number `1`. It is open. -/
def CurlingNumberConjecture : Prop :=
  ∀ S₀ : List ℤ, S₀ ≠ [] → ∃ m, k (S S₀ m) = 1

/-- The curling sequence started from the empty word in which every appended
value is raised to at least `a`. -/
noncomputable def promotedWord (a : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => let V := promotedWord a n
           V ++ [((max a (k V) : ℕ) : ℤ)]

end CurlingNumberPartial
