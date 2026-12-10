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

@[expose] public section

namespace CurlingPartialR64.M008
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.RecordBreak

open CurlingPartialR64.M001.CurlingNumberPartial
/-- At a mismatch with the preceding p-periodic suffix, a new power
of period q cannot reach one step past the p-shift if the old power
still covers the q-shift. -/
theorem mismatch_period_gap {α : Type*} {x : ℕ → α} {n p q a b : ℕ}
    (old : IsPow x n p (a+1)) (next : IsPow x (n+1) q (b+1))
    (mismatch : x n ≠ x (n-p)) (hb : 0 < b) :
    b*q ≤ p ∨ a*p < q := by
  by_contra! h
  obtain ⟨hp, hlen, fold⟩ := old
  obtain ⟨hq, hlen', fnew⟩ := next
  simp only [Nat.add_mul, Nat.one_mul] at hlen hlen' fold fnew
  have hqle : q ≤ b*q := by
    simpa using Nat.mul_le_mul_right q hb
  have e₁ := fnew n (by omega) (by omega)
  have e₂ := fold (n-q) (by omega) (by omega)
  have e₃ := fnew (n-p) (by omega) (by omega)
  apply mismatch
  rw [e₁, e₂, e₃, Nat.sub_sub, Nat.sub_sub, Nat.add_comm q p]

/-- After a record cube breaks, square periods below twice the old
period must be strictly smaller than the old period. -/
theorem square_period_after_broken_cube {α : Type*} {x : ℕ → α} {n p q : ℕ}
    (old : IsPow x n p 3) (next : IsPow x (n+1) q 2)
    (mismatch : x n ≠ x (n-p)) : q < p ∨ 2*p < q := by
  have gap := mismatch_period_gap (a := 2) (b := 1) old next mismatch (by decide)
  have hpq : p ≠ q := by
    intro h
    subst q
    exact mismatch (next.2.2 n (by omega) (by have := next.1; omega))
  omega

/-- The last two full copies of the p-root determine whether the
endpoint carries any cube of period at most p. A long square after
the endpoint transports a short cube from the earlier endpoint. -/
theorem transfer_earlier_cube {α : Type*} {x : ℕ → α} {n p q r : ℕ}
    (old : IsPow x n p 3) (next : IsPow x (n+1) q 2)
    (long : 2*p < q) (short : r ≤ p) (earlier : IsPow x (n-q) r 3) :
    IsPow x n r 3 := by
  obtain ⟨hp, hlen, fold⟩ := old
  obtain ⟨hq, hlen', fnew⟩ := next
  obtain ⟨hr, hlen'', fearly⟩ := earlier
  have copied (i : ℕ) (hi : i < n) (hstart : n+1 ≤ i-r+q)
      (hrange : n+r ≤ i+3*r) : x i = x (i-r) := by
    have e₁ := fnew i (by omega) (by omega)
    have e₂ := fnew (i-r) (by omega) (by omega)
    have e₃ := fearly (i-q) (by omega) (by omega)
    rw [e₁, e₂, e₃, Nat.sub_sub, Nat.sub_sub, Nat.add_comm q r]
  refine ⟨hr, by omega, fun i hi hrange => ?_⟩
  by_cases h : n+1 ≤ i-r+q
  · exact copied i hi h hrange
  · have e₁ := fold (i+p) (by omega) (by omega)
    have e₂ := fold (i+p-r) (by omega) (by omega)
    have e₃ := copied (i+p) (by omega) (by omega) (by omega)
    rw [show i+p-p = i by omega] at e₁
    rw [show i+p-r-p = i-r by omega] at e₂
    exact e₁.symm.trans (e₃.trans e₂)

/-- At the first record for minimum cube period, every square ending
in the mismatching letter has strictly smaller period. The earlier
cube assumption only concerns occurrences of that letter past the seed. -/
theorem record_forces_smaller_square {α : Type*} {x : ℕ → α} {n p q seed : ℕ}
    (hseed : seed ≤ p) (old : IsPow x n p 3)
    (minimal : ∀ r, IsPow x n r 3 → p ≤ r)
    (prior : ∀ j, seed ≤ j → j < n → x j = x n → ∃ r < p, IsPow x j r 3)
    (mismatch : x n ≠ x (n-p)) (next : IsPow x (n+1) q 2) :
    q < p := by
  rcases square_period_after_broken_cube old next mismatch with small | big
  · exact small
  · have hq := next.1
    have hlen := next.2.1
    have eqletter := next.2.2 n (by omega) (by omega)
    obtain ⟨r, hr, he⟩ := prior (n-q) (by omega) (by omega) eqletter.symm
    have hh := minimal r (transfer_earlier_cube old next big hr.le he)
    omega

end CurlingNumberPartial.RecordBreak
