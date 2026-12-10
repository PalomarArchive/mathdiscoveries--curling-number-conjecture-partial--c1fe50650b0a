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

@[expose] public section

namespace CurlingPartialR64.M017
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.Computable

open CurlingNumberPartial
/-- `L` ends in `r` copies of its final block of length `p + 1`, for some `p`. -/
def RepOK (L : List ℤ) (r : ℕ) : Prop :=
  r = 0 ∨ ∃ p < L.length, r * (p + 1) ≤ L.length ∧
    L = L.take (L.length - r * (p + 1)) ++
      (List.replicate r (L.drop (L.length - (p + 1)))).flatten

instance (L : List ℤ) : DecidablePred (RepOK L) := fun _ => by
  unfold RepOK; infer_instance

/-- The computable curling number. -/
def kc (L : List ℤ) : ℕ := Nat.findGreatest (RepOK L) L.length

theorem flatten_replicate_succ (Y : List ℤ) (s : ℕ) :
    (List.replicate (s + 1) Y).flatten = (List.replicate s Y).flatten ++ Y := by
  rw [List.replicate_succ', List.flatten_append]; simp

theorem flatten_replicate_length (Y : List ℤ) (r : ℕ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  induction r with
  | zero => simp
  | succ s ih => rw [flatten_replicate_succ, List.length_append, ih]; ring

/-- A literal suffix power gives `RepOK`. -/
theorem repOK_of_witness {L X Y : List ℤ} {r : ℕ} (hY : Y ≠ [])
    (hL : L = X ++ (List.replicate r Y).flatten) : RepOK L r := by
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · exact Or.inl h0
  right
  obtain ⟨p, hp⟩ : ∃ p, Y.length = p + 1 :=
    ⟨Y.length - 1, by have := List.length_pos_iff.mpr hY; omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hlen : L.length = X.length + (s + 1) * (p + 1) := by
    rw [hL, List.length_append, flatten_replicate_length, hp]
  have hlenX : L.length - (s + 1) * (p + 1) = X.length := by omega
  have htake : L.take (L.length - (s + 1) * (p + 1)) = X := by
    rw [hlenX, hL]; simp
  have hdrop : L.drop (L.length - (p + 1)) = Y := by
    have hsplit : L = (X ++ (List.replicate s Y).flatten) ++ Y := by
      rw [hL, flatten_replicate_succ, List.append_assoc]
    have hl : (X ++ (List.replicate s Y).flatten).length = L.length - (p + 1) := by
      rw [List.length_append, flatten_replicate_length, hp]
      rw [Nat.succ_mul] at hlen; omega
    rw [← hl]; conv_lhs => rw [hsplit]
    simp
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [hlen]; nlinarith
  · omega
  · rw [htake, hdrop]; exact hL

/-- `RepOK` gives a literal suffix power. -/
theorem witness_of_repOK {L : List ℤ} {r : ℕ} (h : RepOK L r) :
    ∃ X Y : List ℤ, Y ≠ [] ∧ L = X ++ (List.replicate r Y).flatten := by
  rcases h with h0 | ⟨p, hp, _, hL⟩
  · exact ⟨L, [0], by simp, by simp [h0]⟩
  · refine ⟨_, _, ?_, hL⟩
    intro hnil
    have := congrArg List.length hnil
    simp at this; omega

/-- The curling number equals its computable form. -/
theorem k_eq_kc (L : List ℤ) : k L = kc L := by
  have hset : {r : ℕ | ∃ X Y : List ℤ, Y ≠ [] ∧
      L = X ++ (List.replicate r Y).flatten} = {r | RepOK L r} := by
    ext r
    constructor
    · rintro ⟨X, Y, hY, hL⟩; exact repOK_of_witness hY hL
    · intro h; exact witness_of_repOK h
  have h0 : RepOK L 0 := Or.inl rfl
  have hspec : RepOK L (kc L) := Nat.findGreatest_spec (Nat.zero_le _) h0
  apply le_antisymm
  · rcases List.eq_nil_or_concat L with hL | ⟨L', a, hL⟩
    · subst hL; have := k_le_length ([] : List ℤ); simp at this; omega
    · have hne : L ≠ [] := by rw [hL]; simp
      obtain ⟨X, Y, hY, hw⟩ := k_attained hne
      exact Nat.le_findGreatest (k_le_length L) (repOK_of_witness hY hw)
  · obtain ⟨X, Y, hY, hw⟩ := witness_of_repOK hspec
    exact le_csSup (bddAbove_exponents L) ⟨X, Y, hY, hw⟩

end CurlingNumberPartial.Computable
