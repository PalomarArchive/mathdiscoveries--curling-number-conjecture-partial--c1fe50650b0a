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

namespace CurlingPartialBank.ReachesOneFromRecordRoot

open CurlingNumberPartial

namespace CurlingRecordEscape

open CurlingNumberPartial
open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
open CurlingPartialR64.M014.CurlingNumberPartial.RecordFuture
/-- At a first large cube of period p with earlier threshold B, reaching one from its three bare copies at a delay t with t+6B ≤ 3p+2 guarantees the full orbit reaches one at that same delay. -/
theorem reaches_one_from_record_root {L A Y : List ℤ} {m p B t : ℕ}
    (hL : L ≠ []) (hs : L.length ≤ B) (hp : B < p) (now : k (S L m) = 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (hlen : Y.length = p) (hw : S L m = A ++ (List.replicate 3 Y).flatten)
    (horizon : t+6*B ≤ 3*p+2) (bare : k (S (List.replicate 3 Y).flatten t) = 1) :
    k (S L (m+t)) = 1 :=
  (record_agrees_with_bare_cube hL hs hp now minimal earlier hlen hw horizon).2.trans bare

end CurlingRecordEscape

end CurlingPartialBank.ReachesOneFromRecordRoot
