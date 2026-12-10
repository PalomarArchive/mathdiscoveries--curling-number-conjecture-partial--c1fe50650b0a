/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs

@[expose] public section

namespace CurlingPartialR69.M001
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

/-- Any admissible repetition count is at most the curling number. -/
theorem le_k_of_rep {L X Y : List ℤ} {r : ℕ} (hY : Y ≠ [])
    (hL : L = X ++ (List.replicate r Y).flatten) : r ≤ k L := by
  refine le_csSup ?_ ⟨X, Y, hY, hL⟩
  refine ⟨L.length, ?_⟩
  rintro r ⟨X, Y, hY, hL⟩
  have hlen := congrArg List.length hL
  simp at hlen
  have hpos : 1 ≤ Y.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hY)
  have hmul := Nat.mul_le_mul_left r hpos
  simp only [Nat.mul_one] at hmul
  omega

/-- If a repetition `X Yʳ` with `r ≥ 2` ends a sequence `L ++ [a]`, then
`a` already occurs in `L` (it ends the penultimate copy of `Y`). -/
theorem mem_of_rep_two_le {L X Y : List ℤ} {a : ℤ} {r : ℕ} (hY : Y ≠ [])
    (hr : 2 ≤ r) (h : L ++ [a] = X ++ (List.replicate r Y).flatten) :
    a ∈ L := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hYd := (List.dropLast_append_getLast hY).symm
  obtain ⟨Y', b, rfl⟩ : ∃ Y' b, Y = Y' ++ [b] := ⟨_, _, hYd⟩
  have hsplit : (List.replicate (r + 2) (Y' ++ [b])).flatten =
      ((List.replicate r (Y' ++ [b])).flatten ++ (Y' ++ [b]) ++ Y') ++ [b] := by
    simp [List.replicate_succ', List.flatten_append, List.append_assoc]
  rw [hsplit, ← List.append_assoc] at h
  obtain ⟨hL, hab⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at hab
  rw [hab, hL]
  simp

/-- **Fresh last term.** If the last term `a` of `L ++ [a]` does not occur in
`L`, the curling number of `L ++ [a]` is `1`. -/
theorem k_append_singleton_eq_one {L : List ℤ} {a : ℤ} (ha : a ∉ L) :
    k (L ++ [a]) = 1 := by
  have hge : 1 ≤ k (L ++ [a]) := le_k_of_rep (X := []) (Y := L ++ [a])
    (by simp) (by simp)
  have hle : k (L ++ [a]) ≤ 1 := by
    refine csSup_le ?_ ?_
    · exact ⟨0, L ++ [a], [0], by simp, by simp⟩
    rintro r ⟨X, Y, hY, hL⟩
    by_contra hr
    exact ha (mem_of_rep_two_le hY (by omega) hL)
  omega

/-- Extension step from step `n` to `n+1`. -/
theorem S_succ (S₀ : List ℤ) (n : ℕ) :
    S S₀ (n + 1) = S S₀ n ++ [((k (S S₀ n) : ℕ) : ℤ)] := by
  simp [S]

/-- If the curling number of the current sequence is a fresh value, the next
step has curling number `1`. -/
theorem k_S_succ_eq_one_of_fresh (S₀ : List ℤ) (n : ℕ)
    (h : ((k (S S₀ n) : ℕ) : ℤ) ∉ S S₀ n) : k (S S₀ (n + 1)) = 1 := by
  rw [S_succ]
  exact k_append_singleton_eq_one h

end CurlingNumberPartial
