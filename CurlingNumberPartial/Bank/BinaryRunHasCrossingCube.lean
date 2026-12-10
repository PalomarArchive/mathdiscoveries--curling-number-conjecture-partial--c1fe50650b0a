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
public import CurlingNumberPartial.R69.M013
public import CurlingNumberPartial.R69.M014
public import CurlingNumberPartial.R69.M017
public import CurlingNumberPartial.R69.M018
public import CurlingNumberPartial.R69.M021
public import CurlingNumberPartial.R69.M023
public import CurlingNumberPartial.R69.M024
public import CurlingNumberPartial.R69.M025
public import CurlingNumberPartial.R69.M026

@[expose] public section

namespace CurlingPartialBank.BinaryRunHasCrossingCube

open CurlingNumberPartial

open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M007.CurlingNumberPartial
open CurlingPartialR69.M009.CurlingNumberPartial
open CurlingPartialR69.M004.CurlingNumberPartial
open CurlingPartialR69.M010.CurlingNumberPartial
open CurlingPartialR69.M013.CurlingNumberPartial
open CurlingPartialR69.M014.CurlingNumberPartial
open CurlingPartialR69.M017.CurlingNumberPartial
namespace CurlingNumberPartial

section

end

end CurlingNumberPartial

section
open CurlingPartialR69.M023.CurlingExcursion
open CurlingPartialR69.M024.CurlingRestart
open CurlingPartialR69.M025.CurlingPowerBound
open CurlingPartialR69.M026.CurlingCertificate
namespace CurlingNumberPartial

/-- In any run of 42 consecutive binary outputs two and
three, the first departure from the order-two promoted word occurs before
offset 41. It emits three where the promoted word emits two, and every
terminal cube at that step extends into the word present before the run. -/
theorem binary_run_has_crossing_cube {W : List ℤ} (j : ℕ)
    (hb : ∀ i ≤ 41, 2 ≤ k (S W (j+i)) ∧ k (S W (j+i)) ≤ 3) :
    ∃ i < 41, S W (j+i) = S W j ++ CurlingPartialR69.M023.CurlingExcursion.promotedWord 2 i ∧
      max 2 (k (CurlingPartialR69.M023.CurlingExcursion.promotedWord 2 i)) = 2 ∧ k (S W (j+i)) = 3 ∧
      ∀ X Y : List ℤ, Y ≠ [] → S W (j+i) = X ++ (List.replicate 3 Y).flatten →
        i < 3*Y.length := by
  have ht := floor_two_exceeds_three (CurlingPartialR69.M023.CurlingExcursion.promotedWord 2) rfl (fun _ => rfl)
  obtain ⟨i,hi,hp,hd,hcross⟩ := crossing_before_overshoot j hb ht
  have := (hb i hi.le).2
  have h3 : k (S W (j+i)) = 3 := by omega
  rw [h3] at hcross
  exact ⟨i,hi,hp,by omega,h3,hcross⟩

end CurlingNumberPartial

end

end CurlingPartialBank.BinaryRunHasCrossingCube
