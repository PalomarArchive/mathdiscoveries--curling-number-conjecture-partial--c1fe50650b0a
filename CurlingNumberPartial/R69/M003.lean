/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R69.M001
public import CurlingNumberPartial.R69.M002

@[expose] public section

namespace CurlingPartialR69.M003
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

/-- Iterating an eventual period of an arbitrary function `c : ℕ → ℤ`. -/
theorem periodic_iter_add (c : ℕ → ℤ) {N p : ℕ}
    (hper : ∀ m, N ≤ m → c (m + p) = c m) (j i : ℕ) :
    c (N + (j * p + i)) = c (N + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show N + ((j + 1) * p + i) = (N + (j * p + i)) + p by ring,
      hper _ (by omega), ih]

/-- An eventually periodic function, read over `j` full periods from `N`,
is the `j`-fold repetition of its first period block. -/
theorem map_range_mul_of_periodic (c : ℕ → ℤ) (N p j : ℕ)
    (hper : ∀ m, N ≤ m → c (m + p) = c m) :
    (List.range (j * p)).map (fun i => c (N + i)) =
      (List.replicate j ((List.range p).map fun i => c (N + i))).flatten := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show (j + 1) * p = j * p + p by ring, List.range_add, List.map_append,
      ih, List.replicate_succ', List.flatten_append, List.map_map]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro i _
    exact periodic_iter_add c hper j i

end CurlingNumberPartial
