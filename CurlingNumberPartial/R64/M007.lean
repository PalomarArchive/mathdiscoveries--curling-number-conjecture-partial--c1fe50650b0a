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

@[expose] public section

namespace CurlingPartialR64.M007
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

/-- Cyclic rotation identity for repeated concatenation. -/
theorem rotate_power_append (U V : List ℤ) (r : ℕ) :
    (List.replicate r (U ++ V)).flatten ++ U = U ++ (List.replicate r (V ++ U)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]
    rw [ih]

/-- In a `{2, 3}` orbit, three consecutive `2` outputs force the next output to be `3`. -/
theorem two_three_rise_after_three_twos {T₀ : List ℤ}
    (h23 : ∀ n, k (S T₀ n) = 2 ∨ k (S T₀ n) = 3)
    {n : ℕ} (h0 : k (S T₀ n) = 2) (h1 : k (S T₀ (n + 1)) = 2) (h2 : k (S T₀ (n + 2)) = 2) :
    k (S T₀ (n + 3)) = 3 := by
  have hw3 : S T₀ (n + 3) = S T₀ n ++ (List.replicate 3 [(2 : ℤ)]).flatten := by
    change ((S T₀ n ++ [Int.ofNat (k (S T₀ n))]) ++ [Int.ofNat (k (S T₀ (n + 1)))]) ++
      [Int.ofNat (k (S T₀ (n + 2)))] = _
    simp [h0, h1, h2, List.append_assoc]
  have hge3 : 3 ≤ k (S T₀ (n + 3)) :=
    le_csSup (bddAbove_exponents _) ⟨S T₀ n, [(2 : ℤ)], by simp, hw3⟩
  rcases h23 (n + 3) with h | h <;> omega

/-- Indexing into the generated tail: for `t < n`, `(S L n)[L.length + t]?` equals
`some (Int.ofNat (k (S L t)))`. -/
theorem S_getElem?_generated (L : List ℤ) {n t : ℕ} (ht : t < n) :
    (S L n)[L.length + t]? = some (Int.ofNat (k (S L t))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hlt : t < n
    · have hidx : L.length + t < (S L n).length := by rw [S_length]; omega
      simp only [S]
      rw [List.getElem?_append_left hidx]
      exact ih hlt
    · have heq : t = n := by omega
      subst heq
      have hlen : (S L t).length = L.length + t := S_length L t
      simp only [S]
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]

end CurlingNumberPartial
