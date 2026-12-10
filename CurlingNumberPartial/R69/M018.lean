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
public import CurlingNumberPartial.R69.M009
public import CurlingNumberPartial.R69.M010
public import CurlingNumberPartial.R69.M011
public import CurlingNumberPartial.R69.M013
public import CurlingNumberPartial.R69.M014
public import CurlingNumberPartial.R69.M017

@[expose] public section

namespace CurlingPartialR69.M018
open _root_.CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M008.CurlingNumberPartial
namespace CurlingNumberPartial

/-- No finite window predictor, initialized at the actual window and using
the true generated symbols as inputs, agrees throughout this interval. -/
theorem window_predictor_mismatch (W : List ℤ) (M N w : ℕ) (g : List ℤ → ℕ)
    (hM : ∀ m, k (S W m) ≤ M) :
    ∃ j < (M+1)^(w+1), k (S W (N+j+w)) ≠
      g ((List.range w).map (fun i => (k (S W (N+j+i)) : ℤ))) := by
  classical
  let Q := Fin w → Fin (M+1)
  let word (v : Q) := List.ofFn (fun i => ((v i).val : ℤ))
  let F : Q → Q := fun v i =>
    if h : i.val+1 < w then v ⟨i.val+1,h⟩
    else ⟨min (g (word v)) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let V : ℕ → Q := fun j i => ⟨k (S W (N+j+i.val)), Nat.lt_succ_of_le (hM _)⟩
  have hword (j : ℕ) : word (V j) =
      (List.range w).map (fun i => (k (S W (N+j+i)) : ℤ)) := by
    apply List.ext_getElem <;> simp [word, V]
  obtain ⟨t, ht, hne⟩ := finite_predictor_mismatch F (fun v => g (word v)) (V 0) W M (N+w) hM
  have hcard : (M+1) * Fintype.card Q = (M+1)^(w+1) := by
    simp [Q, pow_succ, Nat.mul_comm]
  rw [hcard] at ht
  by_contra! hall
  have hagree (j : ℕ) (hj : j < (M+1)^(w+1)) : k (S W (N+j+w)) = g (word (V j)) := by
    simpa only [hword] using hall j hj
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
      · have heq : N+(j+1)+i.val = N+j+w := by omega
        simp only [F, dite_eq_right h, V, heq]
        rw [← hagree j (by omega), min_eq_left (hM _)]
  apply hne
  rw [hiter t le_rfl, show N+w+t = N+t+w by omega, hagree t ht]

/-- A bounded trajectory must either fall below the specified level or
exceed it with no short attaining block, within each stated interval. -/
theorem low_value_or_long_higher_power (W : List ℤ) (M a B N : ℕ)
    (hM : ∀ m, k (S W m) ≤ M) :
    ∃ j < (M+1)^(M*B+1), let m := N+j+M*B
      k (S W m) < a ∨ (a < k (S W m) ∧ ∀ X Y : List ℤ, Y ≠ [] →
        S W m = X ++ (List.replicate (k (S W m)) Y).flatten → B < Y.length) := by
  let w := M*B
  obtain ⟨j, hj, hne⟩ := window_predictor_mismatch W M N w (fun v => max a (k v)) hM
  refine ⟨j, hj, ?_⟩
  let m := N+j+w
  let T := (List.range w).map (fun i => (k (S W (N+j+i)) : ℤ))
  let P := S W (N+j)
  have hsplit : S W m = P ++ T := S_add W (N+j) w
  change k (S W m) ≠ max a (k T) at hne
  change k (S W m) < a ∨ _
  by_cases hlow : k (S W m) < a
  · exact Or.inl hlow
  have hle : k T ≤ k (S W m) := by
    by_cases he : T = []
    · have hz := k_le_length T
      simp [he] at hz
      simp [he, hz]
    obtain ⟨X, Y, hY, h⟩ := k_attained he
    apply le_k_of_rep (X := P ++ X) hY
    rw [hsplit, List.append_assoc]
    exact congrArg (P ++ ·) h
  have ha : a < k (S W m) := by omega
  refine Or.inr ⟨ha, ?_⟩
  intro X Y hY he
  by_contra! hy
  let R := (List.replicate (k (S W m)) Y).flatten
  have hR : R.length ≤ w := by
    simpa [R, w] using Nat.mul_le_mul (hM m) hy
  have hlen := congrArg List.length (hsplit.symm.trans he)
  change (P ++ T).length = (X ++ R).length at hlen
  simp only [List.length_append] at hlen
  have ht : T.length = w := by simp [T]
  have hx : P.length ≤ X.length := by omega
  have hcut := congrArg (List.drop P.length) (hsplit.symm.trans he)
  rw [List.drop_left, List.drop_append_of_le_length hx] at hcut
  have hge : k (S W m) ≤ k T := le_k_of_rep hY hcut
  omega

end CurlingNumberPartial
