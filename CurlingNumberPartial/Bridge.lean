/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Vocab
public import CurlingNumberPartial.R64.M010
public import CurlingNumberPartial.R64.M027
public import CurlingNumberPartial.R69.M023

set_option autoImplicit false

/-!
# Bridges between the chain vocabulary and the stated vocabulary

The proved chains read the orbit through their own copies of `word` and
`promotedWord`, and state factor conditions through end-anchored windows.
These lemmas identify those objects with the plain `List` notions used in
the main statements.
-/

@[expose] public section

namespace CurlingNumberPartial

/-- The chain's orbit reader agrees with `word`. -/
theorem chain_word_eq (L : List ℤ) :
    CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow.word L = word L := by
  funext i
  rw [CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow.word, word,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [S_length]; omega),
    Option.getD_some]

/-- The chain's promoted word agrees with `promotedWord`. -/
theorem chain_promotedWord_eq (a n : ℕ) :
    CurlingPartialR69.M023.CurlingExcursion.promotedWord a n = promotedWord a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CurlingPartialR69.M023.CurlingExcursion.promotedWord, promotedWord, ih]

/-- Every state of the orbit is a prefix of `word`. -/
theorem S_getElem?_word (L : List ℤ) (m i : ℕ) (hi : i < (S L m).length) :
    (S L m)[i]? = some (word L i) := by
  have extend {a b : ℕ} (hab : a ≤ b) (h : i < (S L a).length) :
      (S L b)[i]? = (S L a)[i]? := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => rfl
    | succ d ih =>
      change (S L (a+d) ++ [_])[i]? = _
      rw [List.getElem?_append_left (by rw [S_length] at h ⊢; omega)]
      exact ih
  have hi' : i < (S L (i+1)).length := by rw [S_length]; omega
  rw [word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some, ← List.getElem?_eq_getElem hi']
  rcases le_total m (i+1) with h | h
  · exact (extend h hi).symm
  · exact extend h hi'

/-- If the orbit, read backwards from position `n`, spells `R`, then the
reversal of `R` is a suffix of the state of length `n`. -/
theorem suffix_of_ends (L R : List ℤ) (n : ℕ) (hn : L.length ≤ n)
    (hlen : R.length ≤ n) (h : ∀ b < R.length, some (word L (n-1-b)) = R[b]?) :
    R.reverse <:+ S L (n - L.length) := by
  have hS : (S L (n - L.length)).length = n := by rw [S_length]; omega
  rw [List.suffix_iff_eq_drop, List.length_reverse, hS]
  apply List.ext_getElem?
  intro c
  rw [List.getElem?_drop]
  rcases lt_or_ge c R.length with hc | hc
  · rw [S_getElem?_word L _ _ (by rw [hS]; omega), List.getElem?_reverse hc]
    have := h (R.length - 1 - c) (by omega)
    rw [show n - 1 - (R.length - 1 - c) = n - R.length + c by omega] at this
    exact this.symm
  · rw [List.getElem?_eq_none (l := S L (n - L.length)) (by rw [hS]; omega),
      List.getElem?_eq_none (l := R.reverse) (by rw [List.length_reverse]; omega)]

/-- Recurrent end-readings of the chain give arbitrarily late suffixes. -/
theorem suffix_often (L R : List ℤ)
    (h : ∀ B, ∃ n ≥ B, R.length ≤ n ∧ ∀ b < R.length,
      some (CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow.word L (n-1-b)) =
        R[b]?) :
    ∀ B, ∃ t ≥ B, R.reverse <:+ S L t := by
  rw [chain_word_eq] at h
  intro B
  obtain ⟨n, hn, hlen, hb⟩ := h (B + L.length)
  exact ⟨n - L.length, by omega, suffix_of_ends L R n (by omega) hlen hb⟩

/-- A window read at consecutive positions from `a` is a contiguous factor. -/
theorem infix_of_getElem? {L M : List ℤ} (a : ℕ)
    (h : ∀ c < M.length, L[a+c]? = M[c]?) : M <:+: L := by
  have key : (L.drop a).take M.length = M := by
    apply List.ext_getElem?
    intro c
    rw [List.getElem?_take, List.getElem?_drop]
    split_ifs with hc
    · exact h c hc
    · exact (List.getElem?_eq_none (by omega)).symm
  have := (List.take_prefix M.length (L.drop a)).isInfix.trans
    (List.drop_suffix a L).isInfix
  rwa [key] at this

/-- An end-anchored window of the chain is a contiguous factor. -/
theorem infix_of_atEnd {W M : List ℤ} {j : ℕ}
    (h : CurlingPartialR64.M027.CurlingFirstFactors.AtEnd W M j) : M <:+: W := by
  obtain ⟨hj, hM, hb⟩ := h
  refine infix_of_getElem? (j+1-M.length) fun c hc => ?_
  have := hb (M.length - 1 - c) (by omega)
  rw [show j - (M.length - 1 - c) = j + 1 - M.length + c by omega,
    show M.length - 1 - (M.length - 1 - c) = c by omega] at this
  exact this

end CurlingNumberPartial
