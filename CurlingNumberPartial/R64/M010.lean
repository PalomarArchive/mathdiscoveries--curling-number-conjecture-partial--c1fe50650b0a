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

@[expose] public section

namespace CurlingPartialR64.M010
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.RecordWindow

open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M008.CurlingNumberPartial.RecordBreak
/-- The orbit read in absolute coordinates. -/
noncomputable def word (L : List ℤ) (i : ℕ) : ℤ :=
  (S L (i+1))[i]'(by rw [S_length]; omega)

private theorem prefix_at (L : List ℤ) (m i : ℕ) (hi : i < (S L m).length) :
    (S L m)[i]? = some (word L i) := by
  have extend {a b : ℕ} (hab : a ≤ b) (h : i < (S L a).length) :
      (S L b)[i]? = (S L a)[i]? := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => rfl
    | succ d ih =>
      change (S L (a+d) ++ [_])[i]? = _
      rw [List.getElem?_append_left (by rw [S_length] at h ⊢; omega)]
      exact ih
  have hi' : i < (S L (i+1)).length := by rw [S_length]; omega
  change _ = some ((S L (i+1))[i]'hi')
  rw [← List.getElem?_eq_getElem hi']
  rcases le_total m (i+1) with h|h
  · exact (extend h hi).symm
  · exact extend h hi'

theorem word_generated (L : List ℤ) (j : ℕ) :
    word L (L.length+j) = Int.ofNat (k (S L j)) := by
  have hh := prefix_at L (j+1) (L.length+j) (by rw [S_length]; omega)
  rw [CurlingPartialR64.M007.CurlingNumberPartial.S_getElem?_generated
    L (Nat.lt_succ_self j)] at hh
  exact (Option.some.inj hh).symm

/-- Each literal suffix power has the same period in absolute orbit coordinates. -/
theorem orbit_power_of_suffix {L X Y : List ℤ} {m r : ℕ} (hY : Y ≠ [])
    (hw : S L m = X ++ (List.replicate r Y).flatten) (hr : 0 < r) :
    IsPow (word L) (L.length+m) Y.length r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  let T := (List.replicate s Y).flatten
  have ht : T.length = s*Y.length := by simp [T]
  have left : S L m = (X ++ Y) ++ T := by
    simpa [T,List.replicate_succ,List.append_assoc] using hw
  have right : S L m = (X ++ T) ++ Y := by
    simpa [T,List.replicate_succ',List.append_assoc] using hw
  have hlen := congrArg List.length left
  simp only [S_length,List.length_append,ht] at hlen
  refine ⟨List.length_pos_iff.mpr hY, by rw [Nat.succ_mul]; omega, fun i hi hlo => ?_⟩
  rw [Nat.succ_mul] at hlo
  have h₁ := prefix_at L m i (by rw [S_length]; omega)
  have h₂ := prefix_at L m (i-Y.length) (by rw [S_length]; omega)
  rw [left,List.getElem?_append_right (by simp only [List.length_append]; omega)] at h₁
  rw [right,List.getElem?_append_left (by simp only [List.length_append,ht]; omega),
    List.getElem?_append_right (by omega)] at h₂
  simp only [List.length_append] at h₁
  rw [show i-(X.length+Y.length) = i-Y.length-X.length by omega] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

private theorem suffix_window_eq (W : List ℤ) (t : ℕ) (hW : W ≠ []) (ht : 0 < t)
    (fits : ∀ X Y : List ℤ, Y ≠ [] → W = X ++ (List.replicate (k W) Y).flatten →
      2 ≤ k W → k W * Y.length ≤ t) : k W = k (W.drop (W.length-t)) := by
  let d := W.length-t
  have hd : d < W.length := by
    have := List.length_pos_iff.mpr hW
    dsimp [d]; omega
  have hn : W.drop d ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_drop]; omega
  apply le_antisymm
  · by_cases h : 2 ≤ k W
    · obtain ⟨X,Y,hY,he⟩ := k_attained hW
      have hf := fits X Y hY he h
      have hl := congrArg List.length he
      simp at hl
      have hdx : d ≤ X.length := by dsimp [d]; omega
      apply le_csSup (bddAbove_exponents _)
      refine ⟨X.drop d,Y,hY,?_⟩
      change W.drop d = _
      conv_lhs => rw [he]
      simp [List.drop_append,Nat.sub_eq_zero_of_le hdx]
    · have := one_le_k hn
      change k W ≤ k (W.drop d)
      omega
  · obtain ⟨X,Y,hY,he⟩ := k_attained hn
    apply le_csSup (bddAbove_exponents _)
    refine ⟨W.take d ++ X,Y,hY,?_⟩
    calc W = W.take d ++ W.drop d := (List.take_append_drop d W).symm
         _ = _ := (congrArg (W.take d ++ ·) he).trans (List.append_assoc ..).symm

/-- At a first large minimum cube period whose two earlier and current
outputs differ (two and three respectively), all information needed for
the next curling number lies in the last two period lengths. -/
theorem binary_record_next_window {L : List ℤ} {m p B : ℕ} (hL : L ≠ [])
    (hseed : L.length ≤ B) (hbig : B < p) (hstage : p ≤ m)
    (record : IsPow (word L) (L.length+m) p 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (now : k (S L m) = 3) (before : k (S L (m-p)) = 2) :
    let W := S L (m+1)
    k W = k (W.drop (W.length-2*p)) := by
  let n := L.length+m
  have diff : word L n ≠ word L (n-p) := by
    rw [show n-p = L.length+(m-p) by dsimp [n]; omega]
    simp [n,word_generated,now,before]
  have prior (i : ℕ) (hi : L.length ≤ i) (hlt : i < n) (heq : word L i = word L n) :
      ∃ r < p, IsPow (word L) i r 3 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have hk : k (S L j) = 3 := by
      simp only [n,word_generated,now,Int.ofNat.injEq] at heq
      exact heq
    obtain ⟨X,Y,hY,hw⟩ := k_attained (S_ne_nil hL j)
    rw [hk] at hw
    obtain ⟨s,hs,hpow⟩ := earlier j (by dsimp [n] at hlt; omega)
      ⟨_,orbit_power_of_suffix hY hw (by decide)⟩
    exact ⟨s,by omega,hpow⟩
  apply suffix_window_eq _ _ (S_ne_nil hL _) (by omega)
  intro X Y hY hw htwo
  let b := k (S L (m+1))-1
  have hb : 0 < b := by dsimp [b]; omega
  have hsucc : k (S L (m+1)) = b+1 := by dsimp [b]; omega
  have next : IsPow (word L) (n+1) Y.length (b+1) := by
    rw [← hsucc]
    exact orbit_power_of_suffix hY hw (by omega)
  have two : IsPow (word L) (n+1) Y.length 2 := by
    have hmul := Nat.mul_le_mul_right Y.length htwo
    rw [hsucc] at hmul
    exact ⟨next.1, hmul.trans next.2.1,
      fun i hi hlo => next.2.2 i hi (by omega)⟩
  have hsmall := record_forces_smaller_square (le_trans hseed hbig.le)
    record minimal prior diff two
  have hgap := mismatch_period_gap (a := 2) (b := b) record next diff hb
  rw [hsucc,Nat.add_mul,Nat.one_mul]
  omega

end CurlingNumberPartial.RecordWindow
