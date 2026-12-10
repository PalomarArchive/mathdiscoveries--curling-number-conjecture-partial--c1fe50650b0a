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
public import CurlingNumberPartial.R64.M017
public import CurlingNumberPartial.R64.M019
public import CurlingNumberPartial.R64.M022
public import CurlingNumberPartial.R64.M027
public import CurlingNumberPartial.R64.M030
public import CurlingNumberPartial.R64.M031
public import CurlingNumberPartial.R64.M032

@[expose] public section

namespace CurlingPartialR64.M034
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.GlueReplay

open _root_.CurlingNumberPartial
open CurlingPartialR64.M030.CurlingNumberPartial (floorSeq IsFloorBlock)
theorem suffix_k_le (A T : List ℤ) : k T ≤ k (A ++ T) := by
  by_cases ht : T = []
  · subst ht
    have h0 := k_le_length []
    simp at h0
    omega
  obtain ⟨X, Y, hn, h⟩ := k_attained ht
  apply le_csSup (bddAbove_exponents (A ++ T))
  exact ⟨A ++ X, Y, hn, by conv_lhs => rw [h, ← List.append_assoc]⟩

end CurlingNumberPartial.GlueReplay
