/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Vocab

set_option autoImplicit false

/-!
# Reading finite orbit prefixes

A list `T` that starts with `L` and whose later entries are the
curling numbers of the entries before them is a prefix of the curling orbit of
`L`. With `k` rewritten to a computable form, these lemmas turn such a
kernel-checked list into facts about `S`, `k` and
`word`, and record that `IsPow` reads its sequence only below its length.
-/

@[expose] public section

namespace CurlingNumberPartial

/-- If `T` starts with `L` and each of its next `N` entries is the
curling number of the entries before it, then the first `N + 1` states of the
orbit of `L` are prefixes of `T`. -/
theorem S_eq_take_of_orbit (L T : List ℤ) (N : ℕ) (hT : T.take L.length = L)
    (hN : L.length + N ≤ T.length)
    (h : ∀ i < N, ((k (T.take (L.length + i)) : ℕ) : ℤ) = T.getD (L.length + i) 0) :
    ∀ i ≤ N, S L i = T.take (L.length + i) := by
  intro i hi
  induction i with
  | zero => simpa [S] using hT.symm
  | succ i ih =>
    have hlt : L.length + i < T.length := by omega
    have hk := h i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hk
    rw [S, ih (by omega), ← Nat.add_assoc, List.take_add_one,
      List.getElem?_eq_getElem hlt, ← hk]
    rfl

/-- Under the hypotheses of `S_eq_take_of_orbit`, the curling numbers of the
first `N` states are the entries of `T` after `L`. -/
theorem k_S_of_orbit (L T : List ℤ) (N : ℕ) (hT : T.take L.length = L)
    (hN : L.length + N ≤ T.length)
    (h : ∀ i < N, ((k (T.take (L.length + i)) : ℕ) : ℤ) = T.getD (L.length + i) 0) :
    ∀ i < N, (k (S L i) : ℤ) = T.getD (L.length + i) 0 := by
  intro i hi
  rw [S_eq_take_of_orbit L T N hT hN h i hi.le]
  exact h i hi

/-- Under the hypotheses of `S_eq_take_of_orbit`, `word L` reads `T` below
`N`. -/
theorem word_of_orbit (L T : List ℤ) (N : ℕ) (hT : T.take L.length = L)
    (hN : L.length + N ≤ T.length)
    (h : ∀ i < N, ((k (T.take (L.length + i)) : ℕ) : ℤ) = T.getD (L.length + i) 0) :
    ∀ i, i + 1 ≤ N → word L i = T.getD i 0 := by
  intro i hi
  have hlt : i < L.length + (i + 1) := by omega
  rw [word, S_eq_take_of_orbit L T N hT hN h (i+1) hi, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take]
  simp only [hlt, ↓reduceIte]

/-- `IsPow x n p m` reads `x` only below `n`. -/
theorem isPow_congr {α : Type*} {x y : ℕ → α} {n p m : ℕ} (h : ∀ i < n, x i = y i) :
    IsPow x n p m ↔ IsPow y n p m := by
  unfold IsPow
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun i hi hle => ?_⟩
  · rw [← h i hi, ← h (i - p) (by omega), h3 i hi hle]
  · rw [h i hi, h (i - p) (by omega), h3 i hi hle]

/-- A power `IsPow x n p m` with `1 ≤ m` has block length `p ≤ n`. -/
theorem IsPow.le {α : Type*} {x : ℕ → α} {n p m : ℕ} (hm : 1 ≤ m) (h : IsPow x n p m) :
    p ≤ n := by
  obtain ⟨_, h2, _⟩ := h
  nlinarith

/-- `IsPow` is decidable for a sequence with decidable equality. -/
instance instDecidableIsPow {α : Type*} [DecidableEq α] (x : ℕ → α) (n p m : ℕ) :
    Decidable (IsPow x n p m) := by
  unfold IsPow; infer_instance

end CurlingNumberPartial
