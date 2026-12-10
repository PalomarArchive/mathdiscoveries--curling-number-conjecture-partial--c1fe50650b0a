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

@[expose] public section

namespace CurlingPartialR69.M021
open _root_.CurlingNumberPartial
open CurlingNumberPartial
namespace SuffixPower

/-- A terminal `r`-th power of a nonempty block bounds the curling number below. -/
theorem le_k_of_suffix_power {w Y : List ℤ} {r : ℕ} (hY : Y ≠ [])
    (h : (List.replicate r Y).flatten <:+ w) : r ≤ k w := by
  obtain ⟨X, hX⟩ := h
  exact le_csSup (bddAbove_exponents w) ⟨X, Y, hY, hX.symm⟩

/-- Below the curling number, some nonempty block has a terminal `r`-th power. -/
theorem suffix_power_of_le_k {w : List ℤ} (hw : w ≠ []) {r : ℕ} (hr : r ≤ k w) :
    ∃ Y : List ℤ, Y ≠ [] ∧ (List.replicate r Y).flatten <:+ w := by
  obtain ⟨X, Y, hY, he⟩ := k_attained hw
  refine ⟨Y, hY, ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
  have hs : (List.replicate r Y).flatten <:+ (List.replicate (k w) Y).flatten := by
    rw [hd, Nat.add_comm, ← List.replicate_append_replicate, List.flatten_append]
    exact List.suffix_append _ _
  rw [he]
  exact hs.trans (List.suffix_append _ _)

end SuffixPower
