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
public import CurlingNumberPartial.R69.M005

@[expose] public section

namespace CurlingPartialR69.M007
open _root_.CurlingNumberPartial
open CurlingPartialR69.M005.CurlingNumberPartial
namespace CurlingNumberPartial

/-- After as many extensions as there are letters in the start, the rotation
bound applies to every symbol of a terminal power of exponent at least two. -/
theorem letters_ge_of_late_power (W X Y : List ℤ) (m r : ℕ)
    (hm : W.length ≤ m) (hr : 1 ≤ r)
    (h : S W m = X ++ (List.replicate (r + 1) Y).flatten) :
    ∀ a ∈ (List.replicate (r + 1) Y).flatten, (r : ℤ) ≤ a := by
  have hlen := congrArg List.length h
  rw [S_length] at hlen
  simp at hlen
  have htwo : 2 * Y.length ≤ (r + 1) * Y.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hy : Y.length ≤ m := by omega
  intro a ha
  obtain ⟨Z, hZ, hz⟩ := List.mem_flatten.mp ha
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hZ
  exact letters_ge_of_generated_power W X _ m r hy h _ hz

/-- A letter below the rotation bound separates every such terminal power
from the preceding part of the word. -/
theorem late_power_after_low_letter (W U V X Y : List ℤ) (a : ℤ) (m r : ℕ)
    (hm : W.length ≤ m) (hr : 1 ≤ r) (ha : a < (r : ℤ))
    (hs : S W m = U ++ a :: V)
    (hp : S W m = X ++ (List.replicate (r + 1) Y).flatten) :
    (List.replicate (r + 1) Y).flatten <:+ V := by
  let T := (List.replicate (r + 1) Y).flatten
  have heq : U ++ a :: V = X ++ T := hs.symm.trans hp
  have hl : U.length + 1 ≤ X.length := by
    by_contra! hlt
    have hz := congrArg (List.drop U.length) heq
    rw [List.drop_left, List.drop_append] at hz
    have hX : X.drop U.length = [] := List.drop_eq_nil_of_le (by omega)
    rw [hX, List.nil_append] at hz
    have haT : a ∈ T := List.mem_of_mem_drop (hz ▸ List.mem_cons_self)
    exact (not_le.mpr ha) (letters_ge_of_late_power W X Y m r hm hr hp a haT)
  refine ⟨X.drop (U.length + 1), ?_⟩
  have hz := congrArg (List.drop (U.length + 1)) heq
  rw [List.drop_append_of_le_length hl] at hz
  simpa using hz.symm

end CurlingNumberPartial
