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
public import CurlingNumberPartial.R64.M034
public import CurlingNumberPartial.R64.M036
public import CurlingNumberPartial.R64.M041
public import CurlingNumberPartial.R64.M065
public import CurlingNumberPartial.R64.M081
public import CurlingNumberPartial.R64.M083

@[expose] public section

namespace CurlingPartialR64.M085
open _root_.CurlingNumberPartial
namespace OrbitPrefix

open CurlingNumberPartial
open CurlingPartialR64.M027.CurlingFirstFactors
open CurlingPartialR64.M036.CurlingRecurrence.CurlingMissingTransition
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- Later stages extend earlier stages. -/
theorem stage_prefix (L : List ℤ) {m m' : ℕ} (h : m ≤ m') :
    ∃ t : List ℤ, S L m' = S L m ++ t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨T,ht⟩ := ih (by omega)
    exact ⟨T ++ [Int.ofNat (k (S L (m+d)))], by
      change S L (m+d) ++ [_] = _
      conv_lhs => lhs; rw [ht]
      exact List.append_assoc _ _ _⟩

/-- Each stage reads the absolute orbit word at every in-range index. -/
theorem stage_getElem_eq_word (L : List ℤ) (m i : ℕ) (hi : i < (S L m).length) :
    (S L m)[i] = word L i := by
  have hi2 : i < (S L (i + 1)).length := by rw [S_length]; omega
  suffices h : (S L m)[i]? = (S L (i + 1))[i]? by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at h
    exact Option.some.inj h
  by_cases hle : m ≤ i + 1
  · obtain ⟨t, ht⟩ := stage_prefix L hle
    rw [ht, List.getElem?_append_left hi]
  · obtain ⟨t, ht⟩ := stage_prefix L (show i + 1 ≤ m by omega)
    rw [ht, List.getElem?_append_left hi2]

end OrbitPrefix
