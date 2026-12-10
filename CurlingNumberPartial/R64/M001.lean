/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs

@[expose] public section

namespace CurlingPartialR64.M001
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

/-- The length-`n` prefix of `x` ends in an `m`-th power of period `p`. -/
def IsPow {α : Type*} (x : ℕ → α) (n p m : ℕ) : Prop :=
  0 < p ∧ m * p ≤ n ∧ ∀ i, i < n → n + p ≤ i + m * p → x i = x (i - p)

/-- Minimal cube periods do not drop when stepping back by one period. -/
theorem cube_step {α : Type*} {x : ℕ → α} {n q r : ℕ} (hq : IsPow x n q 3)
    (hmin : ∀ s, IsPow x n s 3 → q ≤ s) (hr : IsPow x (n - q) r 3) : q ≤ r := by
  obtain ⟨hq0, hqn, hqx⟩ := hq
  obtain ⟨hr0, hrn, hrx⟩ := hr
  by_contra hlt
  push Not at hlt
  by_cases h3 : 3 * r ≤ 2 * q
  · have : IsPow x n r 3 := by
      refine ⟨hr0, by omega, fun i hi hi' => ?_⟩
      rw [hqx i hi (by omega), hrx (i - q) (by omega) (by omega),
        hqx (i - r) (by omega) (by omega)]
      congr 1; omega
    exact absurd (hmin r this) (by omega)
  · have : IsPow x n (q - r) 3 := by
      refine ⟨by omega, by omega, fun i hi hi' => ?_⟩
      have h1 := hqx i hi (by omega)
      have h2 := hqx (i - q) (by omega) (by omega)
      have h3 := hrx (i - q - (q - r)) (by omega) (by omega)
      have h4 := hqx (i - (q - r)) (by omega) (by omega)
      have e1 : i - q - (q - r) - r = i - q - q := by omega
      have e2 : i - (q - r) - q = i - q - (q - r) := by omega
      rw [e1] at h3
      rw [e2] at h4
      rw [h1, h2, h4, h3]
    exact absurd (hmin _ this) (by omega)

/-- A run of equal periods stepping back assembles into a high power. -/
theorem pow_of_chain {α : Type*} {x : ℕ → α} {q : ℕ} (m : ℕ) :
    ∀ n, (∀ i ≤ m, IsPow x (n - i * q) q 3) → (m + 3) * q ≤ n →
      IsPow x n q (m + 3) := by
  induction m with
  | zero => intro n h _; simpa using h 0 le_rfl
  | succ m ih =>
    intro n h hn
    have e1 : (m + 1 + 3) * q = (m + 3) * q + q := by ring
    have h0 : IsPow x n q 3 := by simpa using h 0 (by omega)
    have hprev : IsPow x (n - q) q (m + 3) := by
      refine ih (n - q) (fun i hi => ?_) (by omega)
      have := h (i + 1) (by omega)
      have e : n - (i + 1) * q = n - q - i * q := by
        rw [Nat.sub_sub]; congr 1; ring
      rwa [e] at this
    refine ⟨h0.1, hn, fun i hi hi' => ?_⟩
    by_cases hc : n + q ≤ i + 3 * q
    · exact h0.2.2 i hi hc
    · exact hprev.2.2 i (by omega) (by omega)

/-- If every prefix of length at least `N` ends in a cube, then for every `B`
some prefix of length at least `N` ends in a `B`-th power. -/
theorem exists_high_pow {α : Type*} {x : ℕ → α} {N : ℕ}
    (h : ∀ n, N ≤ n → ∃ p, IsPow x n p 3) (B : ℕ) :
    ∃ n p, N ≤ n ∧ IsPow x n p (B + 3) := by
  classical
  have key : ∀ n, ∃ p, N ≤ n → IsPow x n p 3 ∧ ∀ s, IsPow x n s 3 → p ≤ s := by
    intro n
    by_cases hn : N ≤ n
    · exact ⟨Nat.find (h n hn), fun _ =>
        ⟨Nat.find_spec (h n hn), fun s hs => Nat.find_min' (h n hn) hs⟩⟩
    · exact ⟨0, fun hc => absurd hc hn⟩
  choose p hp using key
  have step : ∀ n, N ≤ n → N ≤ n - p n → p n ≤ p (n - p n) := fun n hn hn' =>
    cube_step (hp n hn).1 (hp n hn).2 (hp _ hn').1
  have bound : ∀ n, N ≤ n → p n ≤ N := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h1 := (hp n hn).1.1
      have h2 := (hp n hn).1.2.1
      by_cases hc : N ≤ n - p n
      · exact (step n hn hc).trans (ih _ (by omega) hc)
      · omega
  have main : ∀ c M, N ≤ M → (∀ n, M ≤ n → p n ≤ c) →
      ∃ n q, N ≤ n ∧ IsPow x n q (B + 3) := by
    intro c
    induction c with
    | zero =>
      intro M hM hc
      have := hc M le_rfl
      have := (hp M hM).1.1
      omega
    | succ c ih =>
      intro M hM hc
      by_cases hex : ∃ M', M ≤ M' ∧ ∀ n, M' ≤ n → p n ≤ c
      · obtain ⟨M', h1, h2⟩ := hex
        exact ih M' (by omega) h2
      · push Not at hex
        obtain ⟨n, hn, hcn⟩ := hex (M + (B + 3) * (c + 1)) (by omega)
        have hpn : p n = c + 1 := le_antisymm (hc n (by omega)) hcn
        have chain : ∀ i ≤ B, p (n - i * (c + 1)) = c + 1 := by
          intro i
          induction i with
          | zero => intro _; simpa using hpn
          | succ i ihi =>
            intro hi
            have hm : (i + 1) * (c + 1) ≤ (B + 3) * (c + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have e : (i + 1) * (c + 1) = i * (c + 1) + (c + 1) := by ring
            have hprev := ihi (by omega)
            have hst := step (n - i * (c + 1)) (by omega) (by omega)
            rw [hprev] at hst
            have e' : n - i * (c + 1) - (c + 1) = n - (i + 1) * (c + 1) := by omega
            rw [e'] at hst
            exact le_antisymm (hc _ (by omega)) hst
        refine ⟨n, c + 1, by omega, pow_of_chain B n (fun i hi => ?_) (by omega)⟩
        have hm : i * (c + 1) ≤ (B + 3) * (c + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have := (hp (n - i * (c + 1)) (by omega)).1
        rwa [chain i hi] at this
  exact main N N le_rfl bound

end CurlingNumberPartial
