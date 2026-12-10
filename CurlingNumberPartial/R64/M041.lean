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

@[expose] public section

namespace CurlingPartialR64.M041
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.HighSuffix

open CurlingPartialR64.M004.CurlingNumberPartial (late_power_letter_bound)
open CurlingPartialR64.M007.CurlingNumberPartial (S_getElem?_generated)
open CurlingPartialR64.M032.CurlingNumberPartial.FloorRun (late_two_gap_structure)
/-- A terminal fourth or higher power at a late stage starts strictly after
every earlier generated two. The exponent need not attain the curling number. -/
theorem high_power_after_two {L X Y : List ℤ} {a n e : ℕ}
    (late : L.length ≤ n) (before : a < n) (two : k (S L a) = 2)
    (high : 4 ≤ e) (pow : S L n = X ++ (List.replicate e Y).flatten) :
    e * Y.length < n-a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have alphabet := late_power_letter_bound late (by omega : 1 ≤ r) pow
  have entry := S_getElem?_generated L before
  rw [two, pow] at entry
  have size := congrArg List.length pow
  simp only [S_length, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul] at size
  by_contra! big
  rw [List.getElem?_append_right (by omega)] at entry
  obtain ⟨Z, mem, letter⟩ := List.mem_flatten.mp (List.mem_of_getElem? entry)
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  have bound := alphabet _ letter
  change (r : ℤ) ≤ 2 at bound
  omega

/-- For each ceiling K there is a bound on the entire length of every
terminal fourth or higher power after a late two in a finite [2,K] run. -/
theorem bounded_high_power_span (K : ℕ) :
    ∃ G : ℕ, ∀ {L X Y : List ℤ} {b n e : ℕ},
      L.length ≤ b+1 → b < n → k (S L b) = 2 →
      (∀ t, b < t → t ≤ n → 2 ≤ k (S L t) ∧ k (S L t) ≤ K) →
      4 ≤ e → S L n = X ++ (List.replicate e Y).flatten →
      e * Y.length < G := by
  classical
  obtain ⟨G, gap⟩ := late_two_gap_structure K
  refine ⟨G, ?_⟩
  intro L X Y b n e late before first bounds high pow
  let P := fun t => k (S L t) = 2
  let a := Nat.findGreatest P (n-1)
  have ba : b ≤ a := Nat.le_findGreatest (by omega) first
  have an : a ≤ n-1 := Nat.findGreatest_le _
  have two : P a := by
    by_cases zero : a = 0
    · exact (show b = a by omega) ▸ first
    · exact Nat.findGreatest_of_ne_zero rfl zero
  have near : n-a ≤ G := by
    by_contra! far
    obtain ⟨g, small, reset, _⟩ := gap L a (by omega) two
      (fun u hu => bounds _ (by omega) (by omega))
    have absent : ¬ P (a+1+g) := Nat.findGreatest_is_greatest
      (show a < a+1+g by omega) (by omega)
    exact absent reset
  have span := high_power_after_two (by omega) (by omega : a < n) two high pow
  omega

end CurlingNumberPartial.HighSuffix
