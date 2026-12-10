/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R64.M001

@[expose] public section

namespace CurlingPartialR64.M002
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

/-- At exponent at least two, the final letter has an earlier occurrence at
a distance whose product with the curling number fits inside the word. -/
theorem previous_letter_of_repetition (W : List ℤ) (a : ℤ)
    (hk : 2 ≤ k (W ++ [a])) :
    ∃ E Z : List ℤ, W = E ++ a :: Z ∧
      k (W ++ [a]) * (Z.length + 1) ≤ W.length + 1 := by
  obtain ⟨X, Y, hY, hw⟩ := k_attained (by simp : W ++ [a] ≠ [])
  obtain ⟨Z, b, rfl⟩ : ∃ Z b, Y = Z ++ [b] :=
    ⟨_, _, (List.dropLast_append_getLast hY).symm⟩
  have hl := congrArg List.length hw
  simp at hl
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr, Nat.add_comm 2, List.replicate_add, List.flatten_append] at hw
  let E := X ++ (List.replicate r (Z ++ [b])).flatten ++ Z
  have he : W ++ [a] = (E ++ b :: Z) ++ [b] := by
    simpa [E, List.append_assoc] using hw
  have hb : a = b := by
    simpa only [List.getLast?_concat, Option.some.injEq] using congrArg List.getLast? he
  subst b
  exact ⟨E, Z, List.append_cancel_right he, by omega⟩

/-- An absent letter in a suffix at least as long as the preceding prefix
forces curling number one when appended. -/
theorem k_one_after_absent_in_half (P T : List ℤ) (a : ℤ)
    (hLen : P.length ≤ T.length) (ha : a ∉ T) :
    k ((P ++ T) ++ [a]) = 1 := by
  have hpos := one_le_k (by simp : (P ++ T) ++ [a] ≠ [])
  by_contra h
  have hk : 2 ≤ k ((P ++ T) ++ [a]) := by omega
  obtain ⟨E, Z, he, hgap⟩ := previous_letter_of_repetition _ _ hk
  have htwice := Nat.mul_le_mul_right (Z.length + 1) hk
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons] at hl hgap
  have hindex : P.length ≤ E.length := by omega
  have hmem : (P ++ T)[E.length]? = some a := by
    rw [he, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rw [List.getElem?_append_right hindex] at hmem
  exact ha (List.mem_of_getElem? hmem)

/-- Every output of a never-one orbit belongs to the original seed. -/
theorem output_in_seed_of_never_one (L : List ℤ) (h : ∀ n, k (S L n) ≠ 1) (n : ℕ) :
    Int.ofNat (k (S L n)) ∈ L := by
  have prior (t : ℕ) : Int.ofNat (k (S L t)) ∈ S L t := by
    by_contra hc
    apply h (t+1)
    exact k_one_after_absent_in_half [] (S L t) _ (Nat.zero_le _) hc
  have contained (t : ℕ) : ∀ a ∈ S L t, a ∈ L := by
    induction t with
    | zero => exact fun _ ha => ha
    | succ t ih =>
      intro a ha
      rcases List.mem_append.mp ha with hm | hm
      · exact ih _ hm
      · obtain rfl := List.mem_singleton.mp hm
        exact ih _ (prior t)
  exact contained n _ (prior n)

/-- The bounded-output subgoal of the target assembly. -/
theorem bounded_of_never_one (L : List ℤ) (_hL : L ≠ []) (h : ∀ n, k (S L n) ≠ 1) :
    ∃ M : ℕ, ∀ n, k (S L n) ≤ M := by
  refine ⟨L.toFinset.sup Int.toNat, fun n => ?_⟩
  have hm := output_in_seed_of_never_one L h n
  simpa using (Finset.le_sup (f := Int.toNat) (List.mem_toFinset.mpr hm))

end CurlingNumberPartial
