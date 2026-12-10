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
public import CurlingNumberPartial.R69.M018
public import CurlingNumberPartial.R69.M021
public import CurlingNumberPartial.R69.M023

@[expose] public section

namespace CurlingPartialR69.M024
open _root_.CurlingNumberPartial
open CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M021.SuffixPower
open CurlingPartialR69.M023.CurlingExcursion
namespace CurlingRestart

private theorem suffix_le {U V : List ℤ} (hs : U <:+ V) : k U ≤ k V := by
  by_cases h : U = []
  · have := k_le_length U
    rw [h, List.length_nil] at this
    rw [h]
    omega
  obtain ⟨X,Y,hy,hp⟩ := k_attained h
  exact le_k_of_suffix_power hy ((show (List.replicate (k U) Y).flatten <:+ U from
    ⟨X, hp.symm⟩).trans hs)

private theorem promoted_length (a j : ℕ) : (CurlingPartialR69.M023.CurlingExcursion.promotedWord a j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [CurlingPartialR69.M023.CurlingExcursion.promotedWord, ih]

/-- After each cut in a bounded trajectory above a fixed floor, the first
departure from the restarted promoted word is upward. Every attaining power
at that departure reaches strictly before the cut. An overshoot at length
t guarantees the departure strictly before t. -/
theorem crossing_before_overshoot {W : List ℤ} {a M t : ℕ} (j : ℕ)
    (hb : ∀ i ≤ t, a ≤ k (S W (j+i)) ∧ k (S W (j+i)) ≤ M)
    (ht : M < k (CurlingPartialR69.M023.CurlingExcursion.promotedWord a t)) :
    ∃ i < t, S W (j+i) = S W j ++ CurlingPartialR69.M023.CurlingExcursion.promotedWord a i ∧
      max a (k (CurlingPartialR69.M023.CurlingExcursion.promotedWord a i)) < k (S W (j+i)) ∧
      ∀ X Y : List ℤ, Y ≠ [] →
        S W (j+i) = X ++ (List.replicate (k (S W (j+i))) Y).flatten →
        i < k (S W (j+i)) * Y.length := by
  by_contra! hn
  have same (i : ℕ) (hi : i ≤ t) : S W (j+i) = S W j ++ CurlingPartialR69.M023.CurlingExcursion.promotedWord a i := by
    induction i with
    | zero => simp [CurlingPartialR69.M023.CurlingExcursion.promotedWord]
    | succ i ih =>
      have hp := ih (by omega)
      have hs : CurlingPartialR69.M023.CurlingExcursion.promotedWord a i <:+ S W (j+i) := ⟨S W j,hp.symm⟩
      have hlo := max_le (hb i (by omega)).1 (suffix_le hs)
      have heq : k (S W (j+i)) = max a (k (CurlingPartialR69.M023.CurlingExcursion.promotedWord a i)) := by
        by_contra he
        obtain ⟨X,Y,hy,hpow,hfit⟩ := hn i (by omega) hp (by omega)
        have hsmall : (List.replicate (k (S W (j+i))) Y).flatten <:+ CurlingPartialR69.M023.CurlingExcursion.promotedWord a i :=
          List.suffix_of_suffix_length_le (show _ <:+ S W (j+i) from ⟨X,hpow.symm⟩) hs
            (by simpa [promoted_length] using hfit)
        have := le_k_of_suffix_power hy hsmall
        omega
      rw [show j+(i+1) = (j+i)+1 by omega, S_succ, heq, hp]
      simp [CurlingPartialR69.M023.CurlingExcursion.promotedWord, List.append_assoc]
  have hle := suffix_le (show CurlingPartialR69.M023.CurlingExcursion.promotedWord a t <:+ S W (j+t) from ⟨S W j,(same t le_rfl).symm⟩)
  have := (hb t le_rfl).2
  omega

end CurlingRestart
