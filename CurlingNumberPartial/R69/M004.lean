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

@[expose] public section

namespace CurlingPartialR69.M004
open _root_.CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
namespace CurlingNumberPartial

/-- Rotating a power: `(Z' ++ [b])^(n+1) = Z' ++ (b :: Z')^n ++ [b]`. -/
theorem flatten_replicate_succ_snoc (Z' : List ℤ) (b : ℤ) (n : ℕ) :
    (List.replicate (n + 1) (Z' ++ [b])).flatten =
      Z' ++ (List.replicate n (b :: Z')).flatten ++ [b] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ,
      List.flatten_cons]
    simp

/-- **Curling numbers rise by at most one.** If `L ++ [a]` ends in `Zᶠ`, then
`L` ends in `f - 1` copies of a rotation of `Z`. -/
theorem k_append_singleton_le (L : List ℤ) (a : ℤ) :
    k (L ++ [a]) ≤ k L + 1 := by
  rcases Nat.lt_or_ge (k (L ++ [a])) 2 with hlt | hge
  · omega
  obtain ⟨X, Z, hZ, hL⟩ := k_attained (L := L ++ [a]) (by simp)
  obtain ⟨f, hf⟩ : ∃ f, k (L ++ [a]) = f + 1 := ⟨k (L ++ [a]) - 1, by omega⟩
  obtain ⟨Z', b, rfl⟩ : ∃ Z' b, Z = Z' ++ [b] :=
    ⟨_, _, (List.dropLast_append_getLast hZ).symm⟩
  rw [hf, flatten_replicate_succ_snoc, ← List.append_assoc,
    ← List.append_assoc] at hL
  obtain ⟨hL', -⟩ := List.append_inj' hL rfl
  have hle := le_k_of_rep (L := L) (X := X ++ Z') (Y := b :: Z') (r := f)
    (by simp)
    (by rw [hL', List.append_assoc])
  omega

/-- The curling tail rises by at most one per step. -/
theorem k_S_succ_le (S₀ : List ℤ) (m : ℕ) :
    k (S S₀ (m + 1)) ≤ k (S S₀ m) + 1 := by
  rw [S_succ]
  exact k_append_singleton_le _ _

/-- The curling tail is never eventually constant. -/
theorem tail_not_eventually_const (S₀ : List ℤ) (N v : ℕ) :
    ¬ ∀ m, N ≤ m → k (S S₀ m) = v := by
  intro h
  exact curling_tail_not_eventually_periodic S₀
    ⟨N, 1, Nat.one_pos, fun m hm => by rw [h (m + 1) (by omega), h m hm]⟩

/-- Discrete intermediate value: a sequence below `w` at `a` and at least
`w` at `b ≥ a` crosses upward through `w` at some step `j ∈ [a, b)`. -/
theorem exists_cross_up (t : ℕ → ℕ) (w a : ℕ) (ha : t a < w) :
    ∀ b, a ≤ b → w ≤ t b → ∃ j, a ≤ j ∧ j < b ∧ t j < w ∧ w ≤ t (j + 1) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro hb; omega
  | succ b hab ih =>
    intro hb
    by_cases hlt : t b < w
    · exact ⟨b, hab, by omega, hlt, hb⟩
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih (by omega)
      exact ⟨j, h1, by omega, h3, h4⟩

/-- In the never-`1` regime the tail is bounded by `∑ x ∈ S₀, x.toNat`. -/
theorem tail_le_toNat_sum_of_never_one (S₀ : List ℤ)
    (h2 : ∀ m, 2 ≤ k (S S₀ m)) (m : ℕ) :
    k (S S₀ m) ≤ (S₀.map Int.toNat).sum := by
  have hmem : (((k (S S₀ m) : ℕ) : ℤ)).toNat ∈ S₀.map Int.toNat :=
    List.mem_map.mpr ⟨_, tail_mem_of_never_one S₀ h2 m, rfl⟩
  simpa using List.le_sum_of_mem hmem

end CurlingNumberPartial
