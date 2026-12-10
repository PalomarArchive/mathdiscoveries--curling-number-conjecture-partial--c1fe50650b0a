/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R69.M001
public import CurlingNumberPartial.R69.M002
public import CurlingNumberPartial.R69.M003
public import CurlingNumberPartial.R69.M004

@[expose] public section

namespace CurlingPartialR69.M005
open _root_.CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
namespace CurlingNumberPartial

private theorem pow_rotate_prefix (A B : List ℤ) (r : ℕ) :
    (List.replicate r (A ++ B)).flatten ++ A =
      A ++ (List.replicate r (B ++ A)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc] at ih ⊢
    rw [ih]

/-- Before a generated letter in the last copy of a power, the preceding
prefix ends in rotated copies of the same block. -/
theorem generated_letter_ge_of_power (W X A B : List ℤ) (a : ℤ) (n r : ℕ)
    (h : S W (n + (B.length + 1)) =
      X ++ (List.replicate (r + 1) (A ++ a :: B)).flatten) :
    (r : ℤ) ≤ a := by
  let Y := A ++ a :: B
  have hend : S W ((n + 1) + B.length) =
      ((X ++ (List.replicate r Y).flatten ++ A) ++ [a]) ++ B := by
    rw [show n + 1 + B.length = n + (B.length + 1) by omega, h]
    simp [Y, List.replicate_succ', List.append_assoc]
  rw [S_add] at hend
  have hlen : ((List.range B.length).map
      (fun t => (k (S W (n + 1 + t)) : ℤ))).length = B.length := by simp
  obtain ⟨hs, -⟩ := List.append_inj' hend hlen
  change S W n ++ [(k (S W n) : ℤ)] = _ at hs
  obtain ⟨hp, ha⟩ := List.append_inj' hs (by rfl)
  have hk : r ≤ k (S W n) := by
    apply le_k_of_rep (X := X ++ A) (Y := (a :: B) ++ A) (by simp)
    rw [hp, List.append_assoc, pow_rotate_prefix, List.append_assoc]
  have he : (k (S W n) : ℤ) = a := by simpa using ha
  exact he ▸ (show (r : ℤ) ≤ (k (S W n) : ℤ) by exact_mod_cast hk)

/-- Every symbol of a repeated suffix lies above its exponent minus one
when the last copy was generated after the start. -/
theorem letters_ge_of_generated_power (W X Y : List ℤ) (m r : ℕ)
    (hy : Y.length ≤ m)
    (h : S W m = X ++ (List.replicate (r + 1) Y).flatten) :
    ∀ a ∈ Y, (r : ℤ) ≤ a := by
  intro a ha
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
  apply generated_letter_ge_of_power W X A B a (m - (B.length + 1)) r
  have hb : B.length + 1 ≤ m := le_trans (by simp) hy
  rwa [Nat.sub_add_cancel hb]

end CurlingNumberPartial
