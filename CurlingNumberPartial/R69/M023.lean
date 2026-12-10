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

@[expose] public section

namespace CurlingPartialR69.M023
open _root_.CurlingNumberPartial
open CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M007.CurlingNumberPartial
namespace CurlingExcursion

/-- The generalized curling sequence with minimum output a, started empty. -/
noncomputable def promotedWord (a : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => let V := promotedWord a n
           V ++ [((max a (k V) : ℕ) : ℤ)]

/-- Once a low letter has occurred, clipping the current output at a
removes all dependence on the prefix up to and including that letter. -/
theorem clip_after_low {W P V : List ℤ} {a j : ℕ} {c : ℤ}
    (ha : 1 ≤ a) (hj : W.length ≤ j) (hc : c < (a : ℤ))
    (hcut : S W j = P ++ c :: V) :
    max a (k (S W j)) = max a (k V) := by
  have hmono : k V ≤ k (S W j) := by
    by_cases hv : V = []
    · subst V
      have := k_le_length ([] : List ℤ)
      simp at this
      omega
    obtain ⟨X,Y,hy,h⟩ := k_attained hv
    apply le_k_of_rep (X := P ++ c :: X) hy
    simpa only [hcut, List.cons_append, List.append_assoc] using
      congrArg (fun T => P ++ c :: T) h
  apply le_antisymm _ (max_le_max_left a hmono)
  by_cases hle : k (S W j) ≤ a
  · exact (max_le (le_max_left _ _) (hle.trans (le_max_left _ _)))
  have hn : S W j ≠ [] := by rw [hcut]; simp
  obtain ⟨X,Y,hy,h⟩ := k_attained hn
  let e := k (S W j)-1
  have he : k (S W j) = e+1 := by dsimp [e]; omega
  rw [he] at h
  have hac : (a : ℤ) ≤ (e : ℤ) := by exact_mod_cast (show a ≤ e by omega)
  obtain ⟨Q,hq⟩ := late_power_after_low_letter W P V X Y c j e hj
    (by omega) (hc.trans_le hac) hcut h
  have ht := le_k_of_rep hy hq.symm
  exact max_le_max_left a (by omega)

/-- Every high excursion following a late low letter agrees with the
promoted word through its entire high prefix. The clipped outputs agree
also at the next step, even if that step ends the excursion. -/
theorem excursion_prefix {W : List ℤ} {a n t : ℕ}
    (ha : 1 ≤ a) (hn : W.length ≤ n+1) (hl : k (S W n) < a)
    (hh : ∀ i < t, a ≤ k (S W (n+1+i))) :
    S W (n+1+t) = S W (n+1) ++ promotedWord a t ∧
    max a (k (S W (n+1+t))) = max a (k (promotedWord a t)) := by
  induction t with
  | zero =>
    refine ⟨by simp [promotedWord], ?_⟩
    exact clip_after_low (P := S W n) (c := (k (S W n) : ℤ)) ha hn
      (by exact_mod_cast hl) (by simp [S, promotedWord])
  | succ t ih =>
    obtain ⟨hp,he⟩ := ih (fun i hi => hh i (by omega))
    have hout : k (S W (n+1+t)) = max a (k (promotedWord a t)) := by
      rwa [max_eq_right (hh t (by omega))] at he
    have hp' : S W (n+1+(t+1)) = S W (n+1) ++ promotedWord a (t+1) := by
      rw [show n+1+(t+1) = (n+1+t)+1 by omega, S_succ, hout, hp]
      simp [promotedWord, List.append_assoc]
    refine ⟨hp', clip_after_low (P := S W n) (c := (k (S W n) : ℤ)) ha
      (by omega) (by exact_mod_cast hl) ?_⟩
    simpa [S_succ, List.append_assoc] using hp'

end CurlingExcursion
