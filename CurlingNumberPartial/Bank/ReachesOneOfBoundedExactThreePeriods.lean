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
public import CurlingNumberPartial.R64.M083
public import CurlingNumberPartial.R64.M085
public import CurlingNumberPartial.R64.M097
public import CurlingNumberPartial.R64.M098
public import CurlingNumberPartial.R64.M103

@[expose] public section

namespace CurlingPartialBank.ReachesOneOfBoundedExactThreePeriods

open CurlingNumberPartial

namespace CurlingNumberPartial.ExactThree
open CurlingPartialR64.M041.CurlingNumberPartial.HighSuffix (bounded_high_power_span)
open CurlingPartialR64.M006.CurlingNumberPartial.CubePeriods (late_unbounded_ge_three_periods)
open CurlingPartialR64.M036.CurlingRecurrence.CurlingMissingTransition (recurrent_three_twos_then_three)
open CurlingPartialR64.M002.CurlingNumberPartial (bounded_of_never_one)
/-- A nonempty seed reaches one if, from some stage onward and before the first one, each output equal to three has a terminal cube of uniformly bounded period. -/
theorem reaches_one_of_bounded_exact_three_periods (L : List ℤ) (hne : L ≠ [])
    (N P : ℕ) (bounded : ∀ n ≥ N, k (S L n) = 3 → (∀ t < n, k (S L t) ≠ 1) →
      ∃ Y : List ℤ, Y ≠ [] ∧ Y.length ≤ P ∧ (Y ++ Y ++ Y) <:+ S L n) :
    ∃ n, k (S L n) = 1 := by
  by_contra! never
  have lower (n : ℕ) : 2 ≤ k (S L n) := by
    have := one_le_k (S_ne_nil hne n)
    have := never n
    omega
  obtain ⟨K, upper⟩ := bounded_of_never_one L hne never
  obtain ⟨b,late,twos,_⟩ := recurrent_three_twos_then_three L hne never L.length
  have two : k (S L b) = 2 := by simpa using twos 0 (by decide)
  obtain ⟨G, span⟩ := bounded_high_power_span K
  obtain ⟨n, after, high, large⟩ :=
    late_unbounded_ge_three_periods L (max N (b+1)) K
      (fun t _ => lower t) (fun t _ => upper t) (max P G)
  by_cases three : k (S L n) = 3
  · obtain ⟨Y,hy,size,A,eq⟩ := bounded n (by omega) three (fun t _ => never t)
    have h := large A Y hy (by simpa [three, List.replicate_succ, List.append_assoc] using eq.symm)
    omega
  · obtain ⟨A,Y,hy,eq⟩ := k_attained (S_ne_nil hne n)
    have size := span (by omega : L.length ≤ b+1) (by omega : b < n) two
      (fun t _ _ => ⟨lower t, upper t⟩) (by omega : 4 ≤ k (S L n)) eq
    have le : Y.length ≤ k (S L n) * Y.length := by
      simpa using Nat.mul_le_mul_right Y.length (show 1 ≤ k (S L n) by omega)
    have := large A Y hy eq
    omega

end CurlingNumberPartial.ExactThree

end CurlingPartialBank.ReachesOneOfBoundedExactThreePeriods
