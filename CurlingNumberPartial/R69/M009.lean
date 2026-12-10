/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R69.M001
public import CurlingNumberPartial.R69.M002
public import CurlingNumberPartial.R69.M003
public import CurlingNumberPartial.R69.M004
public import CurlingNumberPartial.R69.M005
public import CurlingNumberPartial.R69.M007
public import CurlingNumberPartial.R69.M008

@[expose] public section

namespace CurlingPartialR69.M009
open _root_.CurlingNumberPartial
open CurlingPartialR69.M008.CurlingNumberPartial
namespace CurlingNumberPartial

/-- A bounded curling trajectory disagrees with the curling number of its
last w generated symbols in every sufficiently long interval. -/
theorem window_mismatch_in_interval (W : List ℤ) (M N w : ℕ)
    (hM : ∀ m, k (S W m) ≤ M) :
    ∃ j < (M+1)^(w+1),
      k (S W (N+j+w)) ≠ k ((List.range w).map
        (fun i => (k (S W (N+j+i)) : ℤ))) := by
  classical
  let Q := Fin w → Fin (M+1)
  let word : Q → List ℤ := fun v =>
    List.ofFn (fun i => ((v i).val : ℤ))
  let g : Q → ℕ := fun v => k (word v)
  let F : Q → Q := fun v i =>
    if h : i.val+1 < w then v ⟨i.val+1,h⟩
    else ⟨min (g v) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let V : ℕ → Q := fun j i => ⟨k (S W (N+j+i.val)), Nat.lt_succ_of_le (hM _)⟩
  have hword (j : ℕ) : word (V j) =
      (List.range w).map (fun i => (k (S W (N+j+i)) : ℤ)) := by
    apply List.ext_getElem <;> simp [word, V]
  have hcard : (M+1) * Fintype.card Q = (M+1)^(w+1) := by
    simp [Q, pow_succ, Nat.mul_comm]
  obtain ⟨t, ht, hne⟩ := finite_predictor_mismatch F g (V 0) W M (N+w) hM
  rw [hcard] at ht
  by_contra! hall
  have hagree (j : ℕ) (hj : j < (M+1)^(w+1)) : k (S W (N+j+w)) = g (V j) := by
    simpa [g, hword] using hall j hj
  have hiter (j : ℕ) (hj : j ≤ t) : F^[j] (V 0) = V j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      funext i
      apply Fin.ext
      by_cases h : i.val+1 < w
      · simp only [F, dite_eq_left h, V]
        rw [show N+j+(i.val+1) = N+(j+1)+i.val by omega]
      · have hi := i.isLt
        have heq : N+(j+1)+i.val = N+j+w := by omega
        simp only [F, dite_eq_right h, V, heq]
        rw [← hagree j (by omega), min_eq_left (hM _)]
  apply hne
  rw [hiter t le_rfl, show N+w+t = N+t+w by omega, hagree t ht]

end CurlingNumberPartial
