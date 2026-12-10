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
public import CurlingNumberPartial.R69.M024
public import CurlingNumberPartial.R69.M025
public import CurlingNumberPartial.R69.M026

@[expose] public section

namespace CurlingPartialBank.HighExcursionsAgree

open CurlingNumberPartial

open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M007.CurlingNumberPartial
open CurlingPartialR69.M009.CurlingNumberPartial
open CurlingPartialR69.M004.CurlingNumberPartial
open CurlingPartialR69.M010.CurlingNumberPartial
open CurlingPartialR69.M013.CurlingNumberPartial
open CurlingPartialR69.M014.CurlingNumberPartial
open CurlingPartialR69.M017.CurlingNumberPartial
namespace CurlingNumberPartial

section

end

end CurlingNumberPartial

namespace CurlingNumberPartial

/-- After a late low letter in each of two arbitrary seeds,
the generated letters agree as long as both runs stay above the two low
letters. The low letters themselves may differ. -/
theorem high_excursions_agree (A B : List ℤ) (n m a t : ℕ)
    (_ha : 1 ≤ a) (hn : A.length ≤ n+1) (hm : B.length ≤ m+1)
    (hla : k (S A n) < a) (hlb : k (S B m) < a)
    (hA : ∀ i < t, a ≤ k (S A (n+1+i)))
    (hB : ∀ i < t, a ≤ k (S B (m+1+i))) :
    ∀ i < t, k (S A (n+1+i)) = k (S B (m+1+i)) := by
  have transfer (W D U V : List ℤ) (j s : ℕ) (c : ℤ)
      (hj : W.length ≤ j) (hc : c < (a : ℤ))
      (hcut : S W j = U ++ c :: V) (hs : a ≤ s) (hd : s ≤ k (D ++ V)) :
      k (S W j) ≤ k (D ++ V) := by
    by_cases h : k (S W j) ≤ s
    · exact h.trans hd
    have hne : S W j ≠ [] := by rw [hcut]; simp
    obtain ⟨X, Y, hy, hp⟩ := k_attained hne
    let e := k (S W j)-1
    have he : k (S W j) = e+1 := by dsimp [e]; omega
    rw [he] at hp ⊢
    have hae : (a : ℤ) ≤ (e : ℤ) := by exact_mod_cast (show a ≤ e by omega)
    obtain ⟨Q,hQ⟩ := CurlingPartialR69.M007.CurlingNumberPartial.late_power_after_low_letter
      W U V X Y c j e hj (by omega) (by omega) hcut hp
    apply le_k_of_rep (X := D ++ Q) hy
    rw [← hQ, List.append_assoc]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    let V := (List.range i).map (fun u => (k (S A (n+1+u)) : ℤ))
    have hsa : S A (n+1+i) = S A (n+1) ++ V := S_add A (n+1) i
    have hsb : S B (m+1+i) = S B (m+1) ++ V := by
      rw [S_add]
      congr 1
      apply List.map_congr_left
      intro u hu
      have hj := List.mem_range.mp hu
      exact congrArg NatCast.natCast (ih u hj (by omega)).symm
    have ca : S A (n+1+i) = S A n ++ ((k (S A n) : ℤ) :: V) := by
      simpa [S, List.append_assoc] using hsa
    have cb : S B (m+1+i) = S B m ++ ((k (S B m) : ℤ) :: V) := by
      simpa [S, List.append_assoc] using hsb
    apply le_antisymm
    · rw [hsb]
      exact transfer A (S B (m+1)) (S A n) V _ a _ (by omega)
        (by exact_mod_cast hla) ca le_rfl (hsb ▸ hB i hi)
    · rw [hsa]
      exact transfer B (S A (n+1)) (S B m) V _ a _ (by omega)
        (by exact_mod_cast hlb) cb le_rfl (hsa ▸ hA i hi)

end CurlingNumberPartial

section
open CurlingPartialR69.M023.CurlingExcursion
open CurlingPartialR69.M024.CurlingRestart
open CurlingPartialR69.M025.CurlingPowerBound
open CurlingPartialR69.M026.CurlingCertificate
end

end CurlingPartialBank.HighExcursionsAgree
