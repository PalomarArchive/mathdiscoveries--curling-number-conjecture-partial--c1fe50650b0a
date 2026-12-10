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

@[expose] public section

namespace CurlingPartialR69.M008
open _root_.CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M003.CurlingNumberPartial
namespace CurlingNumberPartial

/-- A deterministic predictor with C states must mispredict a bounded curling
tail in every interval of length (M+1)C, from every initialization. -/
theorem finite_predictor_mismatch {Q : Type*} [Fintype Q]
    (F : Q → Q) (g : Q → ℕ) (q : Q) (W : List ℤ) (M N : ℕ)
    (hM : ∀ m, k (S W m) ≤ M) :
    ∃ i < (M + 1) * Fintype.card Q, k (S W (N + i)) ≠ g (F^[i] q) := by
  classical
  let C := Fintype.card Q
  let f : Fin (C+1) → Q := fun i => F^[i.val] q
  obtain ⟨u,v,huv,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp [C] : Fintype.card Q < Fintype.card (Fin (C+1)))
  obtain ⟨a,b,hab,hb,he⟩ : ∃ a b : ℕ, a < b ∧ b ≤ C ∧ F^[a] q = F^[b] q := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u.val, v.val, h, by omega, heq⟩
    · exact ⟨v.val, u.val, h, by omega, heq.symm⟩
  let p := b - a
  have hp : 0 < p := by dsimp [p]; omega
  let c : ℕ → ℤ := fun i => (g (F^[i] q) : ℤ)
  have hper : ∀ j, a ≤ j → c (j+p) = c j := by
    intro j hj
    have hleft : j + p = (j-a) + b := by dsimp [p]; omega
    conv_rhs => rw [show j = (j-a) + a by omega]
    simp only [c, hleft, Function.iterate_add_apply, he]
  have hlim : a + (M+1)*p ≤ (M+1)*C := by
    calc
      a + (M+1)*p ≤ (M+1)*a + (M+1)*p := Nat.add_le_add_right (by rw [Nat.succ_mul]; omega) _
      _ = (M+1)*(a+p) := (Nat.mul_add _ _ _).symm
      _ ≤ (M+1)*C := Nat.mul_le_mul_left _ (by dsimp [p]; omega)
  by_contra! hg
  let Y := (List.range p).map fun i => c (a+i)
  have hY : Y ≠ [] := by
    have hl : Y.length = p := by simp [Y]
    intro hy
    simp [hy] at hl
    omega
  have hS : S W (N+a+(M+1)*p) = S W (N+a) ++ (List.replicate (M+1) Y).flatten := by
    rw [S_add, ← map_range_mul_of_periodic c a p (M+1) hper]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    have hlt : a+i < (M+1)*C := by omega
    rw [Nat.add_assoc, hg (a+i) hlt]
  have hge := le_k_of_rep hY hS
  have := hM (N+a+(M+1)*p)
  omega

end CurlingNumberPartial
