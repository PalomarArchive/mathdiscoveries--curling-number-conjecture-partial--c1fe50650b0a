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
public import CurlingNumberPartial.R69.M007
public import CurlingNumberPartial.R69.M008
public import CurlingNumberPartial.R69.M009
public import CurlingNumberPartial.R69.M010
public import CurlingNumberPartial.R69.M011

@[expose] public section

namespace CurlingPartialR69.M013
open _root_.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M011.CurlingNumberPartial
namespace CurlingNumberPartial

/-- The left context that distinguishes the two copies at a square jump
has positive length at most twice the old bound minus the new period. -/
theorem generated_square_jump_context (W X Y : List ℤ) (N B m : ℕ)
    (hpos : N + Y.length ≤ m) (hBY : B < Y.length)
    (h2 : ∀ j, 2 ≤ k (S W j))
    (hp : S W m = X ++ (Y ++ Y))
    (hshort : ∀ j, N ≤ j → j < m → ∃ U Z : List ℤ, Z ≠ [] ∧
      S W j = U ++ (List.replicate (k (S W j)) Z).flatten ∧ Z.length ≤ B)
    (hbig : ∀ U Z : List ℤ, Z ≠ [] → S W m = U ++ (Z ++ Z) → B < Z.length) :
    ∃ A D : List ℤ, A ≠ [] ∧ D ≠ [] ∧ Y = A ++ D ++ A ∧
      D <:+ X ∧ ¬ D <:+ Y ∧ D.length + Y.length ≤ 2*B := by
  let n := m - Y.length
  have hn : n + Y.length = m := by dsimp [n]; omega
  obtain ⟨U,Z,hZ,hprev,hzb⟩ := hshort n (by dsimp [n]; omega) (by omega)
  have heq : S W n = X ++ Y := by
    have hs := S_add W n Y.length
    rw [hn, hp, ← List.append_assoc] at hs
    exact (List.append_inj' hs (by simp)).1.symm
  have hprev2 : Z ++ Z <:+ X ++ Y := by
    have ht : k (S W n) - 2 + 2 = k (S W n) := Nat.sub_add_cancel (h2 n)
    have hrep : (List.replicate (k (S W n)) Z).flatten =
        (List.replicate (k (S W n)-2) Z).flatten ++ (Z ++ Z) := by
      conv_lhs => rw [← ht, ← List.replicate_append_replicate, List.flatten_append]
      simp [List.replicate_succ]
    refine ⟨U ++ (List.replicate (k (S W n)-2) Z).flatten, ?_⟩
    rw [List.append_assoc, ← hrep]
    exact hprev.symm.trans heq
  have hnew : ¬ Z ++ Z <:+ Y ++ Y := by
    rintro ⟨P,hP⟩
    have := hbig (X ++ P) Z hZ (by rw [hp, ← hP, List.append_assoc])
    omega
  obtain ⟨A,D,hA,hD,hza,hya,hDX,hDY⟩ :=
    square_jump_border X Y Z hZ (by omega) hprev2 hnew
  refine ⟨A,D,hA,hD,hya,hDX,hDY,?_⟩
  have hzlen := congrArg List.length hza
  have hylen := congrArg List.length hya
  simp only [List.length_append] at hzlen hylen
  omega

end CurlingNumberPartial
