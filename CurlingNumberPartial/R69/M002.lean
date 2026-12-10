/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R69.M001

@[expose] public section

namespace CurlingPartialR69.M002
open _root_.CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
namespace CurlingNumberPartial

/-- Extending `i` more steps appends the next `i` curling numbers. -/
theorem S_add (S₀ : List ℤ) (n i : ℕ) :
    S S₀ (n + i) =
      S S₀ n ++ (List.range i).map (fun t => ((k (S S₀ (n + t)) : ℕ) : ℤ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show n + (i + 1) = (n + i) + 1 from rfl, S_succ, List.range_succ,
      List.map_append, List.map_singleton, ← List.append_assoc, ← ih]

/-- Every entry of `S S₀ n` is an entry of `S₀` or an earlier curling number. -/
theorem mem_S {S₀ : List ℤ} {n : ℕ} {x : ℤ} (hx : x ∈ S S₀ n) :
    x ∈ S₀ ∨ ∃ j < n, x = ((k (S S₀ j) : ℕ) : ℤ) := by
  induction n with
  | zero => left; simpa [S] using hx
  | succ n ih =>
    rw [S_succ, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rcases ih hx with h | ⟨j, hj, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨n, by omega, rfl⟩

/-- **Alphabet invariant (prefix form).** If no curling number up to step
`n + 1` equals `1`, then the curling number at step `n` is an entry of `S₀`. -/
theorem k_S_mem_of_ne_one {S₀ : List ℤ} (n : ℕ)
    (h : ∀ j ≤ n + 1, k (S S₀ j) ≠ 1) : ((k (S S₀ n) : ℕ) : ℤ) ∈ S₀ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hmem : ((k (S S₀ n) : ℕ) : ℤ) ∈ S S₀ n := by
      by_contra hc
      exact h (n + 1) le_rfl (k_S_succ_eq_one_of_fresh S₀ n hc)
    rcases mem_S hmem with h0 | ⟨j, hj, hjeq⟩
    · exact h0
    · rw [hjeq]
      exact ih j hj (fun i hi => h i (by omega))

/-- **Alphabet invariant.** A curling tail that never reaches `1` only uses
entries of the initial sequence. -/
theorem tail_mem_of_never_one (S₀ : List ℤ) (h2 : ∀ m, 2 ≤ k (S S₀ m))
    (m : ℕ) : ((k (S S₀ m) : ℕ) : ℤ) ∈ S₀ :=
  k_S_mem_of_ne_one m (fun j _ => by have := h2 j; omega)

/-- Iterating an eventual period `p` from index `N`. -/
theorem tail_periodic_iter {S₀ : List ℤ} {N p : ℕ}
    (hper : ∀ m, N ≤ m → k (S S₀ (m + p)) = k (S S₀ m)) (j t : ℕ) :
    k (S S₀ (N + j * p + t)) = k (S S₀ (N + t)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show N + (j + 1) * p + t = (N + j * p + t) + p by ring,
      hper _ (by omega), ih]

/-- **No eventually periodic curling tail.** If the curling numbers were
eventually periodic with period `p > 0` from step `N`, the sequence would end
in `j` copies of the period block for every `j`, forcing curling number `≥ j`
at a step whose curling number equals `k (S S₀ N)`. -/
theorem curling_tail_not_eventually_periodic (S₀ : List ℤ) :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ m, N ≤ m → k (S S₀ (m + p)) = k (S S₀ m) := by
  rintro ⟨N, p, hp, hper⟩
  set Y : List ℤ :=
    (List.range p).map (fun t => ((k (S S₀ (N + t)) : ℕ) : ℤ)) with hYdef
  have hY : Y ≠ [] := by
    simp only [hYdef, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  have hblock : ∀ j, S S₀ (N + (j + 1) * p) = S S₀ (N + j * p) ++ Y := by
    intro j
    rw [show N + (j + 1) * p = (N + j * p) + p by ring, S_add]
    congr 1
    rw [hYdef]
    apply List.map_congr_left
    intro t _
    rw [tail_periodic_iter hper j t]
  have hpow : ∀ j, S S₀ (N + j * p) = S S₀ N ++ (List.replicate j Y).flatten := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hblock, ih, List.replicate_succ', List.flatten_append]
      simp
  have hge := le_k_of_rep hY (hpow (k (S S₀ N) + 1))
  have heq := tail_periodic_iter hper (k (S S₀ N) + 1) 0
  simp only [Nat.add_zero] at heq
  omega

end CurlingNumberPartial
