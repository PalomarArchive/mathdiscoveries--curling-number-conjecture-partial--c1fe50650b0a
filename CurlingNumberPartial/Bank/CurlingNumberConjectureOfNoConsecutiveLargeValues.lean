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

namespace CurlingPartialBank.CurlingNumberConjectureOfNoConsecutiveLargeValues

open CurlingNumberPartial

open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
namespace CurlingNumberPartial

/-- If the initial sequence contains no two consecutive
integers `x` and `x + 1` with `x ≥ 2` (for example any sequence whose entries
`≥ 2` are all even, any sequence over `{…, 0, 1, 2, 4, 6, 9}`, or any sequence
with at most one distinct entry `≥ 2`), then repeatedly appending curling
numbers eventually appends `1`. Proof: a curling number rises by at most one
per appended term, and a never-`1` tail only takes values that are entries of
the start, so the tail is non-increasing, hence eventually constant, which is
impossible because a curling tail is never eventually periodic. -/
theorem curling_number_conjecture_of_no_consecutive_large_values
    (S₀ : List ℤ) (h : S₀ ≠ []) (hgap : ∀ x ∈ S₀, 2 ≤ x → x + 1 ∉ S₀) :
    ∃ m, k (S S₀ m) = 1 := by
  classical
  by_contra hne
  simp only [not_exists] at hne
  have h2 : ∀ j, 2 ≤ k (S S₀ j) := fun j => by
    have h1 := one_le_k (S_ne_nil h j)
    have := hne j
    omega
  -- Rotating a power: `(Z' ++ [b])^(n+1) = Z' ++ (b :: Z')^n ++ [b]`.
  have hrot : ∀ (Z' : List ℤ) (b : ℤ) (n : ℕ),
      (List.replicate (n + 1) (Z' ++ [b])).flatten =
        Z' ++ (List.replicate n (b :: Z')).flatten ++ [b] := by
    intro Z' b n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ,
        List.flatten_cons]
      simp
  -- Appending one term raises the curling number by at most one.
  have hrise : ∀ (L : List ℤ) (a : ℤ), k (L ++ [a]) ≤ k L + 1 := by
    intro L a
    rcases Nat.lt_or_ge (k (L ++ [a])) 2 with hlt | hge
    · omega
    obtain ⟨X, Z, hZ, hL⟩ := k_attained (L := L ++ [a]) (by simp)
    obtain ⟨f, hf⟩ : ∃ f, k (L ++ [a]) = f + 1 := ⟨k (L ++ [a]) - 1, by omega⟩
    obtain ⟨Z', b, rfl⟩ : ∃ Z' b, Z = Z' ++ [b] :=
      ⟨_, _, (List.dropLast_append_getLast hZ).symm⟩
    rw [hf, hrot, ← List.append_assoc, ← List.append_assoc] at hL
    obtain ⟨hL', -⟩ := List.append_inj' hL rfl
    have hle := le_k_of_rep (L := L) (X := X ++ Z') (Y := b :: Z') (r := f)
      (by simp) (by rw [hL', List.append_assoc])
    omega
  -- Under the gap hypothesis the never-`1` tail is non-increasing.
  have hdec : ∀ m, k (S S₀ (m + 1)) ≤ k (S S₀ m) := by
    intro m
    have hle : k (S S₀ (m + 1)) ≤ k (S S₀ m) + 1 := by
      rw [S_succ]; exact hrise _ _
    rcases Nat.lt_or_ge (k (S S₀ m)) (k (S S₀ (m + 1))) with hlt | hge
    · exfalso
      have heq : k (S S₀ (m + 1)) = k (S S₀ m) + 1 := by omega
      have hm := tail_mem_of_never_one S₀ h2 m
      have hm1 := tail_mem_of_never_one S₀ h2 (m + 1)
      rw [heq] at hm1
      push_cast at hm1
      exact hgap _ hm (by exact_mod_cast h2 m) hm1
    · exact hge
  -- A non-increasing tail is eventually constant: contradiction.
  have hex : ∃ v, ∃ m, k (S S₀ m) = v := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hanti : ∀ m, N ≤ m → k (S S₀ m) ≤ k (S S₀ N) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hdec m).trans ih
  apply curling_tail_not_eventually_periodic S₀
  refine ⟨N, 1, Nat.one_pos, fun m hm => ?_⟩
  have e1 := hanti (m + 1) (by omega)
  have e2 := hanti m hm
  have e3 := Nat.find_min' hex ⟨m + 1, rfl⟩
  have e4 := Nat.find_min' hex ⟨m, rfl⟩
  omega

end CurlingNumberPartial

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

section
open CurlingPartialR69.M023.CurlingExcursion
open CurlingPartialR69.M024.CurlingRestart
open CurlingPartialR69.M025.CurlingPowerBound
open CurlingPartialR69.M026.CurlingCertificate
end

end CurlingPartialBank.CurlingNumberConjectureOfNoConsecutiveLargeValues
