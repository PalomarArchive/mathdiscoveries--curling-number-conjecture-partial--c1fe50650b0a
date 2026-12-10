/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CurlingNumberPartial.Main
public import CurlingNumberPartial.Orbit

/-!
# Non-vacuity witnesses and definition tests (`CurlingNumberPartial.Sanity`)

Exercises each of the five testable definitions of `Challenge.lean` (`k`, `S`,
`IsPow`, `word`, `promotedWord`) with one affirmative and one negative
kernel-checked theorem (`10` definition tests; `CurlingNumberConjecture` is a
`Prop` and needs none). Supplies exact `∃ …, True` non-vacuity witnesses (`12`)
for the `12` compared theorems whose hypotheses can be met by a finite orbit
prefix, and `2` conditional-on-open-problem receipts `L ↔ ¬ CurlingNumberConjecture`
for `recurrent_2223222` and `recurrent_222322232`, whose hypotheses ask for an
orbit that never reaches curling number one.

The witnesses for the two record theorems use the orbit of `[1]`: its first
`46` entries are checked by kernel evaluation of the computable curling number,
and at stage `44` the state ends in the cube `(2,2,2,3)^3` of minimal period
`4`, every earlier terminal cube having period `1`. The orbit checks rewrite
`k` to an equivalent executable curling-number function `kc` via the
kernel-proved identity `k_eq_kc`.
-/

@[expose] public section

namespace CurlingNumberPartial

open CurlingPartialR64.M017.CurlingNumberPartial.Computable (k_eq_kc)

set_option maxRecDepth 100000

/-! ### Orbit data checked by evaluation -/

/-- The first 46 entries of the orbit of `[1]`. -/
private abbrev gij : List ℤ := [1, 1, 2, 1, 1, 2, 2, 2, 3, 1, 1, 2, 1, 1, 2, 2, 2, 3, 2, 1, 1,
  2, 1, 1, 2, 2, 2, 3, 1, 1, 2, 1, 1, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 3]

private theorem gij_orbit :
    ∀ i < 45, ((k (gij.take ([1].length + i)) : ℕ) : ℤ) = gij.getD ([1].length + i) 0 := by
  simp only [k_eq_kc]; decide +kernel

/-- The first 50 entries of the orbit of `[2,2,3,2,2,2,3,2]`. -/
private abbrev bin : List ℤ := [2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3,
  2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2]

private theorem bin_orbit :
    ∀ i < 42, ((k (bin.take (8 + i)) : ℕ) : ℤ) = bin.getD (8 + i) 0 := by
  simp only [k_eq_kc]; decide +kernel

private theorem gij_word : ∀ i < 45, word [1] i = gij.getD i 0 :=
  fun i hi => word_of_orbit [1] gij 45 (by decide) (by decide) gij_orbit i (by omega)

private theorem gij_k : ∀ i < 45, (k (S [1] i) : ℤ) = gij.getD (1 + i) 0 :=
  k_S_of_orbit [1] gij 45 (by decide) (by decide) gij_orbit

private theorem gij_minimal : ∀ r, IsPow (word [1]) ([1].length + 44) r 3 → 4 ≤ r := by
  have hd : ∀ r < 46, IsPow (fun i => gij.getD i 0) 45 r 3 → 4 ≤ r := by decide +kernel
  intro r hr
  rw [isPow_congr fun i hi => gij_word i (by simp at hi; omega)] at hr
  exact hd r (by have := hr.le (by omega); simp at this; omega) hr

private theorem gij_earlier : ∀ j < 44, (∃ s, IsPow (word [1]) ([1].length + j) s 3) →
    ∃ s ≤ 1, IsPow (word [1]) ([1].length + j) s 3 := by
  have hd : ∀ j < 44, ∀ s < 46, IsPow (fun i => gij.getD i 0) (1 + j) s 3 →
      IsPow (fun i => gij.getD i 0) (1 + j) 1 3 := by decide +kernel
  rintro j hj ⟨s, hs⟩
  have hw : ∀ q, IsPow (word [1]) ([1].length + j) q 3 ↔
      IsPow (fun i => gij.getD i 0) (1 + j) q 3 :=
    fun q => isPow_congr fun i hi => gij_word i (by simp at hi; omega)
  rw [hw] at hs
  exact ⟨1, le_refl 1, (hw 1).2 (hd j hj s (by have := hs.le (by omega); omega) hs)⟩

/-! ### Conditional-on-open-problem receipts -/

/-- The hypotheses of `recurrent_2223222` are satisfiable exactly when the
curling number conjecture fails. -/
theorem recurrent_2223222_cond :
    (∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : (∀ n, k (S L n) ≠ 1), ∃ _ : ℕ, True) ↔
      ¬ CurlingNumberConjecture := by
  constructor
  · rintro ⟨L, hL, hn, -, -⟩ h
    obtain ⟨m, hm⟩ := h L hL
    exact hn m hm
  · intro h
    by_contra hc
    apply h
    unfold CurlingNumberConjecture
    intro L hL
    by_contra hm
    exact hc ⟨L, hL, fun n hn => hm ⟨n, hn⟩, 0, trivial⟩

/-- The hypotheses of `recurrent_222322232` are satisfiable exactly when the
curling number conjecture fails. -/
theorem recurrent_222322232_cond :
    (∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : (∀ n, k (S L n) ≠ 1), ∃ _ : ℕ, True) ↔
      ¬ CurlingNumberConjecture :=
  recurrent_2223222_cond

/-! ### Non-vacuity witnesses -/

/-- The first 15 entries of the orbit of `[2,2,2,3,2,2]` (tail length `8`,
curling numbers `2, 3, 2, 2, 2, 3, 3, 2, 1`). -/
private abbrev orb89 : List ℤ := [2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 3, 2, 1]

private theorem orb89_orbit :
    ∀ i < 9, ((k (orb89.take (6 + i)) : ℕ) : ℤ) = orb89.getD (6 + i) 0 := by
  simp only [k_eq_kc]; decide +kernel

private theorem orb89_k : ∀ i < 9, (k (S [2, 2, 2, 3, 2, 2] i) : ℤ) = orb89.getD (6 + i) 0 :=
  k_S_of_orbit [2, 2, 2, 3, 2, 2] orb89 9 (by decide) (by decide) orb89_orbit

private theorem orb89_S : ∀ i ≤ 9, S [2, 2, 2, 3, 2, 2] i = orb89.take (6 + i) :=
  S_eq_take_of_orbit [2, 2, 2, 3, 2, 2] orb89 9 (by decide) (by decide) orb89_orbit

/-- The first 14 entries of the orbit of `[3,3,2,3,3,2,3,3]` (curling numbers
`2, 3, 3, 3, 3, 4`; exercises `Y = [3] ≠ []` and `W.length = 8 > n + 1 = 1`). -/
private abbrev orb10 : List ℤ := [3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 4]

private theorem orb10_orbit :
    ∀ i < 6, ((k (orb10.take (8 + i)) : ℕ) : ℤ) = orb10.getD (8 + i) 0 := by
  simp only [k_eq_kc]; decide +kernel

private theorem orb10_k :
    ∀ i < 6, (k (S [3, 3, 2, 3, 3, 2, 3, 3] i) : ℤ) = orb10.getD (8 + i) 0 :=
  k_S_of_orbit [3, 3, 2, 3, 3, 2, 3, 3] orb10 6 (by decide) (by decide) orb10_orbit

private theorem orb10_S : ∀ i ≤ 6, S [3, 3, 2, 3, 3, 2, 3, 3] i = orb10.take (8 + i) :=
  S_eq_take_of_orbit [3, 3, 2, 3, 3, 2, 3, 3] orb10 6 (by decide) (by decide) orb10_orbit

/-- The first 13 entries of the orbit of `[5,4,3,2,1]` (curling numbers
`1, 2, 1, 1, 2, 2, 2, 3`; exercises `A ≠ B`, `t = 4`, and `B.length = 5 > m + 1 = 4`). -/
private abbrev orb12b : List ℤ := [5, 4, 3, 2, 1, 1, 2, 1, 1, 2, 2, 2, 3]

private theorem orb12b_orbit :
    ∀ i < 8, ((k (orb12b.take (5 + i)) : ℕ) : ℤ) = orb12b.getD (5 + i) 0 := by
  simp only [k_eq_kc]; decide +kernel

private theorem orb12b_k :
    ∀ i < 8, (k (S [5, 4, 3, 2, 1] i) : ℤ) = orb12b.getD (5 + i) 0 :=
  k_S_of_orbit [5, 4, 3, 2, 1] orb12b 8 (by decide) (by decide) orb12b_orbit

theorem reaches_one_of_missing_232223_int_nonvacuous :
    ∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : ¬ [2,3,2,2,2,3] <:+: L, True :=
  ⟨[3, 2, 2, 2, 3, 2, 2, 2], by decide, by decide, trivial⟩

theorem reaches_one_of_missing_32223_nonvacuous :
    ∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : (∀ x ∈ L, x = 2 ∨ x = 3),
      ∃ _ : ¬ [3,2,2,2,3] <:+: L, True :=
  ⟨[2, 2, 2, 3, 2, 2, 3], by decide, by decide, by decide, trivial⟩

theorem reaches_one_of_missing_three_twos_then_three_nonvacuous :
    ∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : ¬ [2,2,2,3] <:+: L, True :=
  ⟨[2, 2, 3, 2, 2, 3], by decide, by decide, trivial⟩

theorem reaches_one_of_no_adjacent_two_three_nonvacuous :
    ∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : ¬ [2,3] <:+: L, True :=
  ⟨[3, 3, 2, 2, 5, 5], by decide, by decide, trivial⟩

theorem curling_number_conjecture_of_no_consecutive_large_values_nonvacuous :
    ∃ S₀ : List ℤ, ∃ _ : S₀ ≠ [], ∃ _ : (∀ x ∈ S₀, 2 ≤ x → x + 1 ∉ S₀), True :=
  ⟨[2, 4, 4, 2, 4, 4, 6, 6], by decide, by decide, trivial⟩

theorem reaches_one_of_eventual_squares_thirteen_nonvacuous :
    ∃ L : List ℤ, ∃ _ : L ≠ [], ∃ _ : (∃ B, ∀ t ≥ B, (∀ i ≤ t, k (S L i) ≠ 1) →
      ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q ++ Q <:+ S L t), True := by
  refine ⟨[2, 2, 2, 3, 2, 2], by decide, ⟨0, fun t _ hne => ?_⟩, trivial⟩
  have hk8 : k (S [2, 2, 2, 3, 2, 2] 8) = 1 := by
    have := orb89_k 8 (by omega); simp at this; omega
  have ht : t < 8 := by
    by_contra hge
    exact hne 8 (by omega) hk8
  rw [orb89_S t (by omega)]
  interval_cases t
  · exact ⟨[2], by decide, by decide, ⟨[2, 2, 2, 3], rfl⟩⟩
  · exact ⟨[2], by decide, by decide, ⟨[2, 2, 2, 3, 2], rfl⟩⟩
  · exact ⟨[2, 2, 2, 3], by decide, by decide, ⟨[], rfl⟩⟩
  · exact ⟨[2, 2, 3, 2], by decide, by decide, ⟨[2], rfl⟩⟩
  · exact ⟨[2], by decide, by decide, ⟨[2, 2, 2, 3, 2, 2, 2, 3], rfl⟩⟩
  · exact ⟨[2], by decide, by decide, ⟨[2, 2, 2, 3, 2, 2, 2, 3, 2], rfl⟩⟩
  · exact ⟨[2, 2, 2, 3], by decide, by decide, ⟨[2, 2, 2, 3], rfl⟩⟩
  · exact ⟨[3], by decide, by decide, ⟨[2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2], rfl⟩⟩

theorem reaches_one_of_bounded_exact_three_periods_nonvacuous :
    ∃ L : List ℤ, ∃ _ : L ≠ [], ∃ N P : ℕ, ∃ _ : (∀ n ≥ N, k (S L n) = 3 →
      (∀ t < n, k (S L t) ≠ 1) →
      ∃ Y : List ℤ, Y ≠ [] ∧ Y.length ≤ P ∧ (Y ++ Y ++ Y) <:+ S L n), True := by
  refine ⟨[2, 2, 2, 3, 2, 2], by decide, 0, 4, fun n _ h3 hlt => ?_, trivial⟩
  have hk8 : k (S [2, 2, 2, 3, 2, 2] 8) = 1 := by
    have := orb89_k 8 (by omega); simp at this; omega
  have hn : n < 9 := by
    by_contra hge
    exact hlt 8 (by omega) hk8
  have hkn := orb89_k n hn
  interval_cases n
  · simp at hkn; omega
  · rw [orb89_S 1 (by omega)]; exact ⟨[2], by decide, by decide, ⟨[2, 2, 2, 3], rfl⟩⟩
  · simp at hkn; omega
  · simp at hkn; omega
  · simp at hkn; omega
  · rw [orb89_S 5 (by omega)]; exact ⟨[2], by decide, by decide, ⟨[2, 2, 2, 3, 2, 2, 2, 3], rfl⟩⟩
  · rw [orb89_S 6 (by omega)]; exact ⟨[2, 2, 2, 3], by decide, by decide, ⟨[], rfl⟩⟩
  · simp at hkn; omega
  · simp at hkn; omega

theorem fourth_power_root_le_eighty_five_nonvacuous :
    ∃ W X Y : List ℤ, ∃ n m : ℕ, ∃ _ : k (S W n) < 3, ∃ _ : n < m,
      ∃ _ : (∀ j, n < j → j ≤ m → k (S W j) ≤ 4),
      ∃ _ : S W m = X ++ (List.replicate 4 Y).flatten, True := by
  refine ⟨[3, 3, 2, 3, 3, 2, 3, 3], [3, 3, 2, 3, 3, 2, 3, 3, 2], [3], 0, 5,
    ?_, by omega, fun j hj1 hj2 => ?_, ?_, trivial⟩
  · have := orb10_k 0 (by omega); simp at this; omega
  · have hkj := orb10_k j (by omega)
    interval_cases j <;> (simp at hkj; omega)
  · rw [orb10_S 5 (by omega)]; rfl

theorem binary_run_has_crossing_cube_nonvacuous :
    ∃ W : List ℤ, ∃ j : ℕ, ∃ _ : (∀ i ≤ 41, 2 ≤ k (S W (j+i)) ∧ k (S W (j+i)) ≤ 3),
      True := by
  have hv : ∀ i ≤ 41, bin.getD (8 + i) 0 = 2 ∨ bin.getD (8 + i) 0 = 3 := by decide +kernel
  refine ⟨[2,2,3,2,2,2,3,2], 0, fun i hi => ?_, trivial⟩
  have hk : (k (S [2,2,3,2,2,2,3,2] i) : ℤ) = bin.getD (8 + i) 0 :=
    k_S_of_orbit [2,2,3,2,2,2,3,2] bin 42 (by decide) (by decide) bin_orbit i (by omega)
  rw [Nat.zero_add]
  rcases hv i hi with h | h <;> rw [h] at hk <;> omega

theorem high_excursions_agree_nonvacuous :
    ∃ A B : List ℤ, ∃ n m a t : ℕ, ∃ _ : 1 ≤ a,
      ∃ _ : k (S A n) < a, ∃ _ : k (S B m) < a,
      ∃ _ : (∀ i < t, a ≤ k (S A (n+1+i))), ∃ _ : (∀ i < t, a ≤ k (S B (m+1+i))),
      ∃ i : ℕ, ∃ _ : i < t, True := by
  refine ⟨[1], [5, 4, 3, 2, 1], 3, 3, 2, 4, by omega, ?_, ?_, fun i hi => ?_, fun i hi => ?_,
    0, by omega, trivial⟩
  · have := gij_k 3 (by omega); simp at this; omega
  · have := orb12b_k 3 (by omega); simp at this; omega
  · interval_cases i
    · change 2 ≤ k (S [1] 4); have := gij_k 4 (by omega); simp at this; omega
    · change 2 ≤ k (S [1] 5); have := gij_k 5 (by omega); simp at this; omega
    · change 2 ≤ k (S [1] 6); have := gij_k 6 (by omega); simp at this; omega
    · change 2 ≤ k (S [1] 7); have := gij_k 7 (by omega); simp at this; omega
  · interval_cases i
    · change 2 ≤ k (S [5, 4, 3, 2, 1] 4); have := orb12b_k 4 (by omega); simp at this; omega
    · change 2 ≤ k (S [5, 4, 3, 2, 1] 5); have := orb12b_k 5 (by omega); simp at this; omega
    · change 2 ≤ k (S [5, 4, 3, 2, 1] 6); have := orb12b_k 6 (by omega); simp at this; omega
    · change 2 ≤ k (S [5, 4, 3, 2, 1] 7); have := orb12b_k 7 (by omega); simp at this; omega

theorem reaches_one_from_record_root_nonvacuous :
    ∃ L A Y : List ℤ, ∃ m p B t : ℕ, ∃ _ : L ≠ [], ∃ _ : L.length ≤ B, ∃ _ : B < p,
      ∃ _ : k (S L m) = 3, ∃ _ : (∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r),
      ∃ _ : (∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
        ∃ s ≤ B, IsPow (word L) (L.length+j) s 3),
      ∃ _ : Y.length = p, ∃ _ : S L m = A ++ (List.replicate 3 Y).flatten,
      ∃ _ : t+6*B ≤ 3*p+2, ∃ _ : k (S (List.replicate 3 Y).flatten t) = 1, True := by
  refine ⟨[1], gij.take 33, [2,2,2,3], 44, 4, 1, 2, by simp, by simp, by omega,
    ?_, gij_minimal, gij_earlier, by simp, ?_, by omega, ?_, trivial⟩
  · have := gij_k 44 (by omega); simp at this; omega
  · rw [S_eq_take_of_orbit [1] gij 45 (by decide) (by decide) gij_orbit 44 (by omega)]
    decide +kernel
  · rw [S_eq_take_of_orbit ((List.replicate 3 [2,2,2,3]).flatten)
      [2,2,2,3,2,2,2,3,2,2,2,3,3,2,1] 3 (by decide) (by decide)
      (by simp only [k_eq_kc]; decide +kernel) 2
      (by omega), k_eq_kc]
    decide +kernel

theorem reaches_one_after_cube_record_iff_nonvacuous :
    ∃ L : List ℤ, ∃ m p B : ℕ, ∃ _ : L ≠ [], ∃ _ : L.length ≤ B, ∃ _ : B < p,
      ∃ _ : p ≤ m, ∃ _ : IsPow (word L) (L.length+m) p 3,
      ∃ _ : (∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r),
      ∃ _ : (∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
        ∃ s ≤ B, IsPow (word L) (L.length+j) s 3),
      ∃ _ : k (S L m) = 3, ∃ _ : k (S L (m-p)) = 2, True := by
  refine ⟨[1], 44, 4, 1, by simp, by simp, by omega, by omega, ?_, gij_minimal,
    gij_earlier, ?_, ?_, trivial⟩
  · rw [isPow_congr fun i hi => gij_word i (by simp at hi; omega)]
    decide +kernel
  · have := gij_k 44 (by omega); simp at this; omega
  · show k (S [1] 40) = 2
    have := gij_k 40 (by omega); simp at this; omega

/-! ### Definition tests -/

theorem k_test_pos : k [1, 1] = 2 := by rw [k_eq_kc]; decide +kernel
theorem k_test_neg : k [1, 2] ≠ 2 := by rw [k_eq_kc]; decide +kernel

theorem S_test_pos : S [1] 2 = [1, 1, 2] := by
  rw [S_eq_take_of_orbit [1] gij 45 (by decide) (by decide) gij_orbit 2 (by omega)]; decide
theorem S_test_neg : S [1] 2 ≠ [1, 1, 1] := by
  rw [S_eq_take_of_orbit [1] gij 45 (by decide) (by decide) gij_orbit 2 (by omega)]; decide

theorem IsPow_test_pos : IsPow (fun _ => (0 : ℤ)) 3 1 3 := by decide
theorem IsPow_test_neg : ¬ IsPow (fun i => (i : ℤ)) 3 1 2 := by decide

theorem word_test_pos : word [1] 2 = 2 := by rw [gij_word 2 (by omega)]; decide
theorem word_test_neg : word [1] 2 ≠ 1 := by rw [gij_word 2 (by omega)]; decide

theorem promotedWord_test_pos : promotedWord 2 4 = [2, 2, 2, 3] := by
  simp only [promotedWord, k_eq_kc]; decide +kernel
theorem promotedWord_test_neg : promotedWord 2 4 ≠ [2, 2, 2, 2] := by
  simp only [promotedWord, k_eq_kc]; decide +kernel

/-! ### Axiom check -/

/--
info: 'CurlingNumberPartial.reaches_one_after_cube_record_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reaches_one_after_cube_record_iff

end CurlingNumberPartial
