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

@[expose] public section

namespace CurlingPartialR64.M065
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial
namespace SuffixLength

/-- Two suffixes of the same list with equal lengths coincide. -/
theorem suffix_eq_of_length_eq {A B T : List ℤ} (hA : A <:+ T) (hB : B <:+ T)
    (hlen : A.length = B.length) : A = B :=
  (List.suffix_of_suffix_length_le hA hB hlen.le).eq_of_length hlen

end SuffixLength
end CurlingNumberPartial
