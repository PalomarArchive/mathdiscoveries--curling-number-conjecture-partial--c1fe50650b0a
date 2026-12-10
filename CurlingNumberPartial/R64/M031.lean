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
public import CurlingNumberPartial.R64.M016
public import CurlingNumberPartial.R64.M017
public import CurlingNumberPartial.R64.M019
public import CurlingNumberPartial.R64.M022
public import CurlingNumberPartial.R64.M027
public import CurlingNumberPartial.R64.M030

@[expose] public section

namespace CurlingPartialR64.M031
open _root_.CurlingNumberPartial
namespace CurlingTwoPositions
open _root_.CurlingNumberPartial
private theorem suffix_k_le (A T : List ℤ) : k T ≤ k (A ++ T) := by
  by_cases ht : T = []
  · subst ht
    have h0 := k_le_length []
    simp at h0
    omega
  obtain ⟨X, Y, hn, h⟩ := k_attained ht
  apply le_csSup (bddAbove_exponents (A ++ T))
  exact ⟨A ++ X, Y, hn, by conv_lhs => rw [h, ← List.append_assoc]⟩

private theorem window_exact {A T X Y : List ℤ} {r : ℕ}
    (hY : Y ≠ []) (hfull : A ++ T = X ++ (List.replicate r Y).flatten)
    (hlen : r * Y.length ≤ T.length) (hr : k (A ++ T) = r) :
    k (A ++ T) = k T := by
  apply le_antisymm _ (suffix_k_le A T)
  rw [hr]
  have he := congrArg List.length hfull
  simp at he
  have hAX : A.length ≤ X.length := by omega
  have hdrop := congrArg (List.drop A.length) hfull
  simp [List.drop_append, Nat.sub_eq_zero_of_le hAX] at hdrop
  exact le_csSup (bddAbove_exponents T) ⟨_, Y, hY, hdrop⟩

/-- Cutting immediately after a letter `a` preserves curling numbers truncated below at
`a + 1`. A suffix power of larger exponent cannot contain the cut letter. -/
theorem max_k_cut_after_letter {L P T : List ℤ} {a n : ℕ} (hlate : L.length ≤ n)
    (hword : S L n = (P ++ [Int.ofNat a]) ++ T) :
    max (a + 1) (k (S L n)) = max (a + 1) (k T) := by
  have hle : k T ≤ k (S L n) := by rw [hword]; exact suffix_k_le _ _
  by_cases hs : k (S L n) ≤ a + 1
  · omega
  obtain ⟨X, Y, hY, hw⟩ := k_attained (show S L n ≠ [] by simp [hword])
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k (S L n) ≠ 0 by omega)
  have hmin := CurlingPartialR64.M004.CurlingNumberPartial.late_power_letter_bound
    hlate (show 1 ≤ r by omega) (hr ▸ hw)
  have hfit : k (S L n) * Y.length ≤ T.length := by
    by_contra hbig
    have hlen := congrArg List.length (hword.symm.trans hw)
    simp at hlen
    have hx : X.length ≤ P.length := by omega
    have hidx : (S L n)[P.length]? = some (Int.ofNat a) := by
      rw [hword, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rw [hw, List.getElem?_append_right hx] at hidx
    obtain ⟨Z, hZ, ha⟩ := List.mem_flatten.mp (List.mem_of_getElem? hidx)
    have haY : Int.ofNat a ∈ Y := (List.mem_replicate.mp hZ).2 ▸ ha
    have hbad : (r : ℤ) ≤ (a : ℤ) := hmin _ haY
    omega
  have heq := window_exact hY (hword.symm.trans hw) hfit (congrArg k hword.symm)
  rw [hword, heq]

end CurlingTwoPositions
