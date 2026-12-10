/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R64.M001
public import CurlingNumberPartial.R64.M002

@[expose] public section

namespace CurlingPartialR64.M004
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

private theorem rotate_power_cut (U V : List ℤ) (r : ℕ) :
    (List.replicate r (U ++ V)).flatten ++ U =
      U ++ (List.replicate r (V ++ U)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [ih]

private theorem extension_split_length (L : List ℤ) (t d : ℕ) :
    ∃ E : List ℤ, S L (t+d) = S L t ++ E ∧ E.length = d := by
  induction d with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ d ih =>
    obtain ⟨E, he, hl⟩ := ih
    refine ⟨E ++ [Int.ofNat (k (S L (t+d)))], ?_, by simp [hl]⟩
    rw [Nat.add_succ, S]
    conv_lhs => lhs; rw [he]
    rw [List.append_assoc]

/-- If the last copy of a suffix power was written by the orbit, each letter
of its repeated block is at least one less than its exponent. -/
theorem generated_power_letter_bound {L X Y : List ℤ} {n r : ℕ}
    (hw : S L n = X ++ (List.replicate (r+1) Y).flatten)
    (hg : Y.length ≤ n) : ∀ a ∈ Y, (r : ℤ) ≤ a := by
  intro a ha
  obtain ⟨U, V, rfl⟩ := List.mem_iff_append.mp ha
  let t := n - (1 + V.length)
  let Y := U ++ a :: V
  let D := (X ++ (List.replicate r Y).flatten) ++ U
  have hn : n = (t+1)+V.length := by
    simp only [List.length_append, List.length_cons] at hg
    dsimp [t]
    omega
  have hw' : S L n = (D ++ [a]) ++ V := by
    rw [hw, List.replicate_succ', List.flatten_append]
    simp [D, Y, List.append_assoc]
  obtain ⟨E, he, hl⟩ := extension_split_length L (t+1) V.length
  have htotal : (S L t ++ [Int.ofNat (k (S L t))]) ++ E = (D ++ [a]) ++ V := by
    change S L (t+1) ++ E = _
    rw [← he, ← hn, hw']
  have hpre := (List.append_inj' htotal hl).1
  obtain ⟨hword, hletter⟩ := List.append_inj' hpre rfl
  have hv : Int.ofNat (k (S L t)) = a := (List.cons.inj hletter).1
  have hrot : S L t = (X ++ U) ++ (List.replicate r ((a :: V) ++ U)).flatten := by
    rw [hword]
    simp only [D, Y, List.append_assoc]
    rw [rotate_power_cut]
  have hlow : r ≤ k (S L t) := le_csSup (bddAbove_exponents _)
    ⟨X ++ U, (a :: V) ++ U, by simp, hrot⟩
  rw [← hv]
  exact Int.ofNat_le.mpr hlow

/-- After at least the seed length many appends, the final block of every
square or higher suffix power is generated, so the letter bound is automatic. -/
theorem late_power_letter_bound {L X Y : List ℤ} {n r : ℕ}
    (hLate : L.length ≤ n) (hr : 1 ≤ r)
    (hw : S L n = X ++ (List.replicate (r+1) Y).flatten) :
    ∀ a ∈ Y, (r : ℤ) ≤ a := by
  apply generated_power_letter_bound hw
  have hl := congrArg List.length hw
  rw [S_length] at hl
  simp at hl
  have htwo := Nat.mul_le_mul_right Y.length (show 2 ≤ r+1 by omega)
  omega

end CurlingNumberPartial
