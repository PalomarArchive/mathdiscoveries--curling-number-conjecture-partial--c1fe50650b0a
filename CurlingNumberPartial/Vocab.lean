/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs

set_option autoImplicit false

/-!
# Curling numbers: the stated vocabulary

The power predicate `IsPow` and the orbit reader `word` used in the main
statements. They live apart from `Defs` because the proved chains define
their own copies under the same short names and open the root namespace;
keeping these out of the chains' imports avoids name ambiguity there.
`Bridge` identifies the copies. `promotedWord` lives in `Defs`, next to `S`,
so that its compiled match agrees with the one-file `Challenge.lean`.
-/

@[expose] public section

namespace CurlingNumberPartial

/-- `IsPow x n p m`: the length-`n` prefix `x 0, ..., x (n-1)` of the sequence `x`
ends in an `m`-th power of a block of length `p ≥ 1`. -/
def IsPow {α : Type*} (x : ℕ → α) (n p m : ℕ) : Prop :=
  0 < p ∧ m * p ≤ n ∧ ∀ i, i < n → n + p ≤ i + m * p → x i = x (i - p)

/-- The curling orbit of `L` read as one infinite sequence: entry `i` (from `0`)
of `S L (i+1)`, which has length `L.length + i + 1 > i`, so the default `0` is
never used. -/
noncomputable def word (L : List ℤ) (i : ℕ) : ℤ :=
  (S L (i+1)).getD i 0

end CurlingNumberPartial
