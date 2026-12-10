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

namespace CurlingPartialBank.FourthPowerRootLeEightyFive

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

/-- After a sufficiently late output below three, if every
subsequent output through the endpoint is at most four, every terminal fourth
power has root length at most 85. -/
theorem fourth_power_root_le_eighty_five {W X Y : List ℤ} {n m : ℕ}
    (hn : W.length ≤ n+1) (hl : k (S W n) < 3) (hnm : n < m)
    (hb : ∀ j, n < j → j ≤ m → k (S W j) ≤ 4)
    (hp : S W m = X ++ (List.replicate 4 Y).flatten) : Y.length ≤ 85 := by
  have ht := floor_three_exceeds_four (CurlingPartialR69.M023.CurlingExcursion.promotedWord 3) rfl (fun _ => rfl)
  have hsize := power_length_after_promoted_overshoot (a := 3) (e := 3)
    (by decide) (by decide) hn hl hb ht hnm le_rfl hp
  omega

end CurlingNumberPartial

end

end CurlingPartialBank.FourthPowerRootLeEightyFive
