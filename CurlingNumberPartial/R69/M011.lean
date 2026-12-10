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

@[expose] public section

namespace CurlingPartialR69.M011
open _root_.CurlingNumberPartial
open CurlingPartialR69.M010.CurlingNumberPartial
namespace CurlingNumberPartial

/-- If a shorter square ends at the preceding block boundary but fails to
end at the new square boundary, its root determines a proper border A of Y.
The intervening D ends the older context and fails to end the current root. -/
theorem square_jump_border (X Y Z : List ℤ) (hz : Z ≠ []) (hlt : Z.length < Y.length)
    (hprev : Z ++ Z <:+ X ++ Y) (hnew : ¬ Z ++ Z <:+ Y ++ Y) :
    ∃ A D : List ℤ, A ≠ [] ∧ D ≠ [] ∧ Z = D ++ A ∧ Y = A ++ D ++ A ∧
      D <:+ X ∧ ¬ D <:+ Y := by
  have h2 : Y.length < 2*Z.length := by
    by_contra! hle
    have h := short_power_lifts_at_previous_boundary X Y Z 2
      (Or.inr (by simpa using hle)) hz hlt.le (by simpa [List.replicate_succ] using hprev)
    exact hnew (by simpa [List.replicate_succ] using h)
  let e := 2*Z.length - Y.length
  let D := Z.take e
  let A := Z.drop e
  have he : e < Z.length := by dsimp [e]; omega
  have hD : D.length = e := by simp [D, Nat.min_eq_left he.le]
  have hA : A.length = Z.length - e := by simp [A]
  have hDA : D ++ A = Z := List.take_append_drop _ _
  obtain ⟨U,hu⟩ := hprev
  have hpair : (U ++ D) ++ (A ++ D ++ A) = X ++ Y := by
    calc
      _ = U ++ ((D ++ A) ++ (D ++ A)) := by simp [List.append_assoc]
      _ = _ := by rw [hDA]; exact hu
  have hlen : (A ++ D ++ A).length = Y.length := by
    simp only [List.length_append,hD,hA]
    dsimp [e] at *
    omega
  obtain ⟨hX,hY⟩ := List.append_inj' hpair hlen
  refine ⟨A,D,?_,?_,hDA.symm,hY.symm,⟨U,hX⟩,?_⟩
  · apply List.length_pos_iff.mp; omega
  · apply List.length_pos_iff.mp; dsimp [e] at hD; omega
  · rintro ⟨P,hP⟩
    apply hnew
    refine ⟨P,?_⟩
    calc
      P ++ (Z ++ Z) = (P ++ D) ++ (A ++ D ++ A) := by rw [← hDA]; simp [List.append_assoc]
      _ = _ := by rw [hP,hY]

end CurlingNumberPartial
