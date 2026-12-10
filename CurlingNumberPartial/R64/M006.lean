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

@[expose] public section

namespace CurlingPartialR64.M006
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.CubePeriods

private theorem S_add (S₀ : List ℤ) (N m : ℕ) : S (S S₀ N) m = S S₀ (N + m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [S, ih]

noncomputable def block (L : List ℤ) (i : ℕ) : ℕ → List ℤ
  | 0 => []
  | t + 1 => block L i t ++ [Int.ofNat (k (S L (i + t)))]

private theorem block_length (L : List ℤ) (i t : ℕ) : (block L i t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [block, ih]

private theorem split_orbit (L : List ℤ) (i t : ℕ) :
    S L (i + t) = S L i ++ block L i t := by
  induction t with
  | zero => simp [block]
  | succ t ih => rw [← Nat.add_assoc, S, block, ih, List.append_assoc]

private theorem same_block {L : List ℤ} {i j t : ℕ}
    (h : ∀ u < t, k (S L (i + u)) = k (S L (j + u))) :
    block L i t = block L j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [block]
    rw [ih (fun u hu => h u (by omega)), h t (by omega)]

private theorem suffix_k_le (A T : List ℤ) : k T ≤ k (A ++ T) := by
  by_cases ht : T = []
  · subst ht
    have h0 := k_le_length []
    simp at h0
    omega
  obtain ⟨X, Y, hn, h⟩ := k_attained ht
  apply le_csSup (bddAbove_exponents (A ++ T))
  exact ⟨A ++ X, Y, hn, by conv_lhs => rw [h, ← List.append_assoc]⟩

private theorem window_exact {A T X Y : List ℤ} {r : ℕ}
    (hY : Y ≠ []) (hfull : A ++ T = X ++ (List.replicate r Y).flatten)
    (hlen : r * Y.length ≤ T.length) (hr : k (A ++ T) = r) :
    k (A ++ T) = k T := by
  apply le_antisymm _ (suffix_k_le A T)
  rw [hr]
  have he := congrArg List.length hfull
  simp at he
  have hAX : A.length ≤ X.length := by omega
  have hdrop := congrArg (List.drop A.length) hfull
  simp [List.drop_append, Nat.sub_eq_zero_of_le hAX] at hdrop
  exact le_csSup (bddAbove_exponents T) ⟨_, Y, hY, hdrop⟩

/-- Quantitative finite-horizon period growth at `k ≥ 3` stages: if an orbit stays inside
`{2, ..., M}` for `T = M * P + (M + 1) * (M - 1) ^ (M * P) + 1` consecutive steps, then some
`k ≥ 3` stage within those `T` steps requires every maximizing witness to have length `> P`. -/
theorem long_ge_three_period_in_finite_run (S₀ : List ℤ) (M P : ℕ) (hM2 : 2 ≤ M)
    (hrun : ∀ n < M * P + (M + 1) * (M - 1) ^ (M * P) + 1,
      2 ≤ k (S S₀ n) ∧ k (S S₀ n) ≤ M) :
    ∃ n < M * P + (M + 1) * (M - 1) ^ (M * P) + 1,
      3 ≤ k (S S₀ n) ∧ ∀ X Y : List ℤ, Y ≠ [] →
        S S₀ n = X ++ (List.replicate (k (S S₀ n)) Y).flatten → P < Y.length := by
  classical
  set B := M * P
  set D := (M - 1) ^ B
  set T := B + (M + 1) * D + 1
  by_contra hno
  push Not at hno
  have hDpos : 1 ≤ D := Nat.one_le_pow B (M - 1) (by omega)
  have hDlt : D < T := by
    have : 1 * D ≤ (M + 1) * D := Nat.mul_le_mul_right D (by omega)
    omega
  have window : ∀ i, i + B < T → k (S S₀ (i + B)) = max 2 (k (block S₀ i B)) := by
    intro i hi
    have hbi := hrun (i + B) hi
    by_cases h3 : 3 ≤ k (S S₀ (i + B))
    · obtain ⟨X, Y, hY, he, hlen⟩ := hno (i + B) hi h3
      have hb : k (S S₀ (i + B)) * Y.length ≤ B := Nat.mul_le_mul hbi.2 hlen
      have hs := split_orbit S₀ i B
      have hweq : k (S S₀ (i + B)) = k (block S₀ i B) := by
        rw [hs]
        exact window_exact hY (hs.symm.trans he) (by rw [block_length]; exact hb)
          (congrArg k hs.symm)
      omega
    · have hs := split_orbit S₀ i B
      have hle : k (block S₀ i B) ≤ k (S S₀ (i + B)) := by
        rw [hs]; exact suffix_k_le _ _
      omega
  let f : Fin (D + 1) → (Fin B → Fin (M - 1)) := fun n u =>
    ⟨k (S S₀ (n.val + u.val)) - 2, by
      have hlt : n.val + u.val < T := by
        have h1 : n.val ≤ D := Nat.le_of_lt_succ n.isLt
        have h2 : u.val < B := u.isLt
        have h3 : 1 * D ≤ (M + 1) * D := Nat.mul_le_mul_right D (by omega)
        omega
      have hr := hrun (n.val + u.val) hlt
      omega⟩
  have hcard : Fintype.card (Fin B → Fin (M - 1)) < Fintype.card (Fin (D + 1)) := by
    simp [D]
  obtain ⟨i', j', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hij_ne : i'.val ≠ j'.val := fun h => hne (Fin.ext h)
  have ⟨i, j, hiD, hjD, hlt_ij, hbase⟩ :
      ∃ i j : ℕ, i ≤ D ∧ j ≤ D ∧ i < j ∧ ∀ u < B, k (S S₀ (i + u)) = k (S S₀ (j + u)) := by
    by_cases hlt : i'.val < j'.val
    · refine ⟨i'.val, j'.val, Nat.le_of_lt_succ i'.isLt, Nat.le_of_lt_succ j'.isLt, hlt, ?_⟩
      intro u hu
      have hv : (f i' ⟨u, hu⟩).val = (f j' ⟨u, hu⟩).val := congrArg (fun g => (g ⟨u, hu⟩).val) heq
      have h1 : i'.val + u < T := by
        have := Nat.le_of_lt_succ i'.isLt
        have : 1 * D ≤ (M + 1) * D := Nat.mul_le_mul_right D (by omega)
        omega
      have h2 : j'.val + u < T := by
        have := Nat.le_of_lt_succ j'.isLt
        have : 1 * D ≤ (M + 1) * D := Nat.mul_le_mul_right D (by omega)
        omega
      have hr1 := hrun (i'.val + u) h1
      have hr2 := hrun (j'.val + u) h2
      dsimp only [f] at hv
      omega
    · refine ⟨j'.val, i'.val, Nat.le_of_lt_succ j'.isLt, Nat.le_of_lt_succ i'.isLt, by omega, ?_⟩
      intro u hu
      have hv : (f j' ⟨u, hu⟩).val = (f i' ⟨u, hu⟩).val :=
        congrArg (fun g => (g ⟨u, hu⟩).val) heq.symm
      have h1 : j'.val + u < T := by
        have := Nat.le_of_lt_succ j'.isLt
        have : 1 * D ≤ (M + 1) * D := Nat.mul_le_mul_right D (by omega)
        omega
      have h2 : i'.val + u < T := by
        have := Nat.le_of_lt_succ i'.isLt
        have : 1 * D ≤ (M + 1) * D := Nat.mul_le_mul_right D (by omega)
        omega
      have hr1 := hrun (j'.val + u) h1
      have hr2 := hrun (i'.val + u) h2
      dsimp only [f] at hv
      omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt_ij)
  have hd_pos : 1 ≤ d := by omega
  have hd_le_D : d ≤ D := by omega
  have hper : ∀ t, j + t < T → k (S S₀ (i + t)) = k (S S₀ (j + t)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro hjt
      by_cases ht : t < B
      · exact hbase t ht
      · have ei : i + t = (i + (t - B)) + B := by omega
        have ej : j + t = (j + (t - B)) + B := by omega
        rw [ei, ej, window (i + (t - B)) (by omega), window (j + (t - B)) (by omega)]
        congr 1
        apply congrArg k
        apply same_block
        intro u hu
        have hsub : (t - B) + u < t := by omega
        have hjt' : j + ((t - B) + u) < T := by omega
        simpa only [Nat.add_assoc] using ih ((t - B) + u) hsub hjt'
  let Y := block S₀ i d
  have hMd_lt : j + M * d < T := by
    have hmul : M * d ≤ M * D := Nat.mul_le_mul_left M hd_le_D
    have hmul2 : D + M * D = (M + 1) * D := by ring
    omega
  have allblocks : ∀ q ≤ M, block S₀ (i + q * d) d = Y := by
    intro q
    induction q with
    | zero => intro _; simp [Y]
    | succ q ih =>
      intro hq
      rw [← ih (by omega)]
      apply same_block
      intro u hu
      have hjt : j + (q * d + u) < T := by
        have h1 : q * d + d = (q + 1) * d := by ring
        have h2 : (q + 1) * d ≤ M * d := Nat.mul_le_mul_right d hq
        omega
      have eqn := (hper (q * d + u) hjt).symm
      simpa only [hd, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using eqn
  have rep : ∀ q ≤ M + 1, S S₀ (i + q * d) = S S₀ i ++ (List.replicate q Y).flatten := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      rw [Nat.succ_mul, ← Nat.add_assoc, split_orbit S₀ (i + q * d) d, ih (by omega),
        allblocks q (by omega), List.replicate_succ', List.flatten_append]
      simp [List.append_assoc]
  have hY : Y ≠ [] := by
    apply List.length_pos_iff.mp
    rw [show Y.length = d from block_length _ _ _]
    omega
  have hidx_end : i + (M + 1) * d < T := by
    have : i + (M + 1) * d = j + M * d := by
      rw [hd]; ring
    omega
  have high : M + 1 ≤ k (S S₀ (i + (M + 1) * d)) :=
    le_csSup (bddAbove_exponents _) ⟨S S₀ i, Y, hY, rep (M + 1) le_rfl⟩
  have hbound := (hrun (i + (M + 1) * d) hidx_end).2
  omega

/-- Any bounded orbit staying at least `2` has a `k ≥ 3` stage requiring maximizing block length `> P`. -/
theorem unbounded_ge_three_periods (S₀ : List ℤ) (M : ℕ)
    (hge2 : ∀ n, 2 ≤ k (S S₀ n)) (hM : ∀ n, k (S S₀ n) ≤ M) (P : ℕ) :
    ∃ n, 3 ≤ k (S S₀ n) ∧ ∀ X Y : List ℤ, Y ≠ [] →
      S S₀ n = X ++ (List.replicate (k (S S₀ n)) Y).flatten → P < Y.length := by
  have hM2 : 2 ≤ M := le_trans (hge2 0) (hM 0)
  obtain ⟨n, _, h3, hP⟩ := long_ge_three_period_in_finite_run S₀ M P hM2
    (fun m _ => ⟨hge2 m, hM m⟩)
  exact ⟨n, h3, hP⟩

/-- Shifted version: any orbit staying in `{2, ..., M}` from time `N` onward has arbitrarily late
`k ≥ 3` stages requiring maximizing block length `> P`. -/
theorem late_unbounded_ge_three_periods (S₀ : List ℤ) (N M : ℕ)
    (hge2 : ∀ n ≥ N, 2 ≤ k (S S₀ n)) (hM : ∀ n ≥ N, k (S S₀ n) ≤ M) (P : ℕ) :
    ∃ n ≥ N, 3 ≤ k (S S₀ n) ∧ ∀ X Y : List ℤ, Y ≠ [] →
      S S₀ n = X ++ (List.replicate (k (S S₀ n)) Y).flatten → P < Y.length := by
  obtain ⟨n, h3, hn⟩ := unbounded_ge_three_periods (S S₀ N) M
    (fun m => by rw [S_add]; exact hge2 _ (by omega))
    (fun m => by rw [S_add]; exact hM _ (by omega)) P
  rw [S_add] at h3 hn
  exact ⟨N + n, by omega, h3, hn⟩

end CurlingNumberPartial.CubePeriods
