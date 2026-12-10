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
public import CurlingNumberPartial.R64.M098
public import CurlingNumberPartial.R64.M103

@[expose] public section

namespace CurlingPartialBank.ReachesOneAfterCubeRecordIff

open CurlingNumberPartial

namespace CurlingRecordTermination

open CurlingNumberPartial
open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- At a first cube whose minimum period p exceeds the earlier threshold and seed length, with outputs two and three at the last two copy boundaries, the next step reaches one exactly when the last 2p entries of that step have curling number one. -/
theorem reaches_one_after_cube_record_iff {L : List ℤ} {m p B : ℕ} (hL : L ≠ [])
    (hseed : L.length ≤ B) (hbig : B < p) (hstage : p ≤ m)
    (record : IsPow (word L) (L.length+m) p 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (now : k (S L m) = 3) (before : k (S L (m-p)) = 2) :
    let W := S L (m+1)
    k W = 1 ↔ k (W.drop (W.length-2*p)) = 1 := by
  dsimp only
  exact congrArg (· = 1) (binary_record_next_window hL hseed hbig hstage record minimal earlier now before) |>.to_iff

end CurlingRecordTermination

end CurlingPartialBank.ReachesOneAfterCubeRecordIff
