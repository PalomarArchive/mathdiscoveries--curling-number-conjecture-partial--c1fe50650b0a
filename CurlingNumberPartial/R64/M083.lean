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
public import CurlingNumberPartial.R64.M007
public import CurlingNumberPartial.R64.M008
public import CurlingNumberPartial.R64.M010
public import CurlingNumberPartial.R64.M014
public import CurlingNumberPartial.R64.M016
public import CurlingNumberPartial.R64.M017
public import CurlingNumberPartial.R64.M019
public import CurlingNumberPartial.R64.M022
public import CurlingNumberPartial.R64.M027
public import CurlingNumberPartial.R64.M030
public import CurlingNumberPartial.R64.M031
public import CurlingNumberPartial.R64.M032
public import CurlingNumberPartial.R64.M034
public import CurlingNumberPartial.R64.M036
public import CurlingNumberPartial.R64.M041
public import CurlingNumberPartial.R64.M065
public import CurlingNumberPartial.R64.M081

@[expose] public section

namespace CurlingPartialR64.M083
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.FirstPowerFactor

open CurlingPartialR64.M019.CurlingFreshSuffix
open CurlingPartialR64.M027.CurlingFirstFactors
open CurlingPartialR64.M081.CurlingNumberPartial.FreshPower
/-- At its first occurrence after the seed, a tested factor forces a one
within the certificate depth, for arbitrary integer left context. -/
theorem initial_factor_or_hit {L M : List ℤ} {fuel : ℕ} (hm : M ≠ [])
    (cert : possible fuel (M.length-1) M = false) (t : ℕ)
    (occ : ∃ j, AtEnd (S L t) M j) :
    (∃ j, AtEnd L M j) ∨ ∃ i < t+fuel, k (S L i) = 1 := by
  classical
  have pos := List.length_pos_iff.mpr hm
  induction t with
  | zero => exact Or.inl occ
  | succ t ih =>
    by_cases prev : ∃ j, AtEnd (S L t) M j
    · rcases ih prev with early | ⟨i,bd,one⟩
      · exact Or.inl early
      · exact Or.inr ⟨i,by omega,one⟩
    right
    let W := S L (t+1)
    have len : W.length = (S L t).length+1 := by simp [W,S]
    have liftOld {j} (hj : j < (S L t).length) (matchW : AtEnd W M j) :
        AtEnd (S L t) M j := by
      refine ⟨hj,matchW.2.1,fun b hb => ?_⟩
      have e := matchW.2.2 b hb
      change (S L t ++ [_])[j-b]? = _ at e
      rwa [List.getElem?_append_left (by omega)] at e
    obtain ⟨j,hj⟩ := occ
    change AtEnd W M j at hj
    have last : j = W.length-1 := by
      by_contra h
      have := hj.1
      exact prev ⟨j,liftOld (by omega) hj⟩
    subst j
    have fit := hj.2.1
    have fresh : FreshTail W (M.length-1) := by
      refine ⟨by omega,?_⟩
      intro j before enough
      by_contra! same
      apply prev
      refine ⟨j,liftOld (by omega) ⟨by omega,by omega,fun b hb => ?_⟩⟩
      exact (same b (by omega)).trans (hj.2.2 b hb)
    have split : W.drop (W.length-M.length) = M := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi hj'
        have e := hj.2.2 (M.length-1-i) (by omega)
        rw [show W.length-1-(M.length-1-i) = W.length-M.length+i by omega,
            show M.length-1-(M.length-1-i) = i by omega,
            List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hj'] at e
        simpa [List.getElem_drop,Nat.add_comm] using Option.some.inj e
    have sub : M <:+ W := split ▸ List.drop_suffix (W.length-M.length) W
    obtain ⟨u,hu,one⟩ := hit_of_failed_power_test fresh sub (by omega) cert
    have add (i : ℕ) : S W i = S L (t+1+i) := by
      induction i with
      | zero => rfl
      | succ i ih => simp [S,ih]
    exact ⟨t+1+u,by omega,by rwa [add] at one⟩

end CurlingNumberPartial.FirstPowerFactor
