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
public import CurlingNumberPartial.R64.M085
public import CurlingNumberPartial.R64.M097

@[expose] public section

namespace CurlingPartialR64.M098
open _root_.CurlingNumberPartial
namespace GeneratedCover
open CurlingNumberPartial
open CurlingPartialR64.M032.CurlingNumberPartial.FloorRun (runBlock runBlock_length S_eq_append_runBlock)
open CurlingPartialR64.M034.CurlingNumberPartial.GlueReplay (suffix_k_le)
theorem take_block {L : List ℤ} {a N i : ℕ} (fit : i ≤ N) :
    (runBlock L a N).take i = runBlock L a i := by
  have split := S_eq_append_runBlock L (a+i) (N-i)
  rw [show a+i+(N-i)=a+N by omega,S_eq_append_runBlock L a N,
    S_eq_append_runBlock L a i,List.append_assoc] at split
  rw [List.append_cancel_left split]
  simpa only [runBlock_length] using
    List.take_left (l₁ := runBlock L a i) (l₂ := runBlock L (a+i) (N-i))

theorem block_letter {L : List ℤ} {a N i : ℕ} (fit : i < N) :
    (runBlock L a N)[i]? = some (Int.ofNat (k (S L (a+i)))) := by
  have h := CurlingPartialR64.M007.CurlingNumberPartial.S_getElem?_generated
    L (n := a+N) (t := a+i) (by omega)
  rw [S_eq_append_runBlock L a N,List.getElem?_append_right (by rw [S_length]; omega),
    S_length,show L.length+(a+i)-(L.length+a)=i by omega] at h
  exact h

theorem square_in_block {L Q : List ℤ} {a N i : ℕ} (fit : i ≤ N)
    (span : 2*Q.length ≤ i) (sq : Q ++ Q <:+ S L (a+i)) :
    Q ++ Q <:+ (runBlock L a N).take i := by
  rw [take_block fit]
  rw [S_eq_append_runBlock] at sq
  exact List.suffix_of_suffix_length_le sq (List.suffix_append ..)
    (by simp [runBlock_length]; omega)

open CurlingPartialR64.M097.CoveredAlphabet (five_after_two propagate)
end GeneratedCover
