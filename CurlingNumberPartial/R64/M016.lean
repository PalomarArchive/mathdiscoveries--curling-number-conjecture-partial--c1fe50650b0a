/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R64.M001
public import CurlingNumberPartial.R64.M002
public import CurlingNumberPartial.R64.M004
public import CurlingNumberPartial.R64.M006
public import CurlingNumberPartial.R64.M007
public import CurlingNumberPartial.R64.M008
public import CurlingNumberPartial.R64.M010
public import CurlingNumberPartial.R64.M014

@[expose] public section

namespace CurlingPartialR64.M016
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.HighChain

open CurlingNumberPartial
/-- The last letter of a nonempty suffix block belongs to the block. -/
theorem last_mem_of_suffix {A Y P : List ℤ} {c : ℤ} (hY : Y ≠ [])
    (h : P ++ [c] = A ++ Y) : c ∈ Y := by
  obtain ⟨Y', y, rfl⟩ := (List.eq_nil_or_concat Y).resolve_left hY
  have h' : P ++ [c] = (A ++ Y') ++ [y] := by simpa [List.append_assoc] using h
  have hc := (List.append_inj' h' (by simp)).2
  simp only [List.singleton_inj] at hc
  simp [hc]

/-- A late output `r+1` with `r ≥ 1` forces the previous output to be at least `r`. -/
theorem late_output_pred_ge (L : List ℤ) (hL : L ≠ []) {n r : ℕ}
    (hLate : L.length ≤ n + 1) (hr : 1 ≤ r) (hk : r + 1 ≤ k (S L (n + 1))) :
    r ≤ k (S L n) := by
  obtain ⟨X, Y, hY, hw⟩ := k_attained (S_ne_nil hL (n + 1))
  obtain ⟨s, hs⟩ : ∃ s, k (S L (n + 1)) = s + 1 := ⟨k (S L (n + 1)) - 1, by omega⟩
  rw [hs] at hw
  have hbound :=
    CurlingPartialR64.M004.CurlingNumberPartial.late_power_letter_bound
      hLate (show 1 ≤ s by omega) hw
  have hsplit : S L n ++ [Int.ofNat (k (S L n))] =
      (X ++ (List.replicate s Y).flatten) ++ Y := by
    have : S L (n + 1) = S L n ++ [Int.ofNat (k (S L n))] := rfl
    rw [← this, hw, List.replicate_succ', List.flatten_append]
    simp [List.append_assoc]
  have hmem := last_mem_of_suffix hY hsplit
  have := hbound _ hmem
  have : (s : ℤ) ≤ (k (S L n) : ℤ) := by simpa using this
  omega

end CurlingNumberPartial.HighChain
