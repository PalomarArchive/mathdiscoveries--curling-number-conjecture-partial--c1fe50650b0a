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

@[expose] public section

namespace CurlingPartialR64.M030
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

open CurlingPartialR64.M002.CurlingNumberPartial (k_one_after_absent_in_half)
open CurlingPartialR64.M007.CurlingNumberPartial (rotate_power_append)
private theorem suffix_k_le (A T : List ℤ) : k T ≤ k (A ++ T) := by
  by_cases ht : T = []
  · have := k_le_length T
    simp [ht] at *
    omega
  obtain ⟨X,Y,hn,h⟩ := k_attained ht
  exact le_csSup (bddAbove_exponents _) ⟨A ++ X,Y,hn,by conv_lhs => rw [h, ← List.append_assoc]⟩
/-- The floor-`m` curling sequence of length `n` (in forward order). -/
noncomputable def floorSeq (m : ℕ) : ℕ → List ℤ
  | 0 => []
  | j + 1 => floorSeq m j ++ [Int.ofNat (max m (k (floorSeq m j)))]

theorem floorSeq_length (m n : ℕ) : (floorSeq m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [floorSeq, ih]

theorem floorSeq_prefix {m i j : ℕ} (h : i ≤ j) :
    ∃ T : List ℤ, floorSeq m j = floorSeq m i ++ T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨T, hT⟩ := ih (by omega)
    refine ⟨T ++ [Int.ofNat (max m (k (floorSeq m (i + d))))], ?_⟩
    rw [show i + (d + 1) = (i + d) + 1 by omega, floorSeq, hT, List.append_assoc]

theorem floorSeq_take {m i j : ℕ} (h : i ≤ j) :
    (floorSeq m j).take i = floorSeq m i := by
  obtain ⟨T, hT⟩ := floorSeq_prefix (m := m) h
  rw [hT, List.take_append_of_le_length (by rw [floorSeq_length])]
  simp [floorSeq_length]

theorem floorSeq_getElem? {m j n : ℕ} (h : j < n) :
    (floorSeq m n)[j]? = some (Int.ofNat (max m (k (floorSeq m j)))) := by
  obtain ⟨T, hT⟩ := floorSeq_prefix (m := m) (show j + 1 ≤ n by omega)
  rw [hT, floorSeq, List.append_assoc, List.getElem?_append_right (by rw [floorSeq_length])]
  simp [floorSeq_length]

theorem k_nil_eq_zero : k [] = 0 := by
  have h := k_le_length []
  simp at h
  exact h

theorem floorSeq_zero_getElem? (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (floorSeq m n)[0]? = some (Int.ofNat m) := by
  rw [floorSeq_getElem? hn]
  simp [floorSeq, k_nil_eq_zero]

private theorem replicate_flatten_length (Y : List ℤ) (r : ℕ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  simp

private theorem replicate_flatten_succ_right (Y : List ℤ) (r : ℕ) :
    (List.replicate (r + 1) Y).flatten = (List.replicate r Y).flatten ++ Y := by
  rw [List.replicate_succ', List.flatten_append]
  simp

private theorem replicate_flatten_getElem?_mod {Y : List ℤ} {r i : ℕ}
    (hY : Y ≠ []) (hi : i < r * Y.length) :
    (List.replicate r Y).flatten[i]? = Y[i % Y.length]? := by
  have hYpos : 0 < Y.length := List.length_pos_iff.mpr hY
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hlt : i < Y.length
    · rw [List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
    · have hle : Y.length ≤ i := by omega
      rw [List.getElem?_append_right hle]
      have hsub : i - Y.length < r * Y.length := by
        rw [Nat.succ_mul] at hi; omega
      rw [ih hsub]
      have hmod : (i - Y.length) % Y.length = i % Y.length := by
        have heq : i = (i - Y.length) + Y.length := by omega
        conv_rhs => rw [heq]
        rw [Nat.add_mod_right]
      rw [hmod]

private theorem mem_of_interval_in_replicate {W X Y : List ℤ} {r s : ℕ}
    (hY : Y ≠ []) (hw : W = X ++ (List.replicate r Y).flatten)
    (hs : X.length ≤ s) (hend : s + Y.length ≤ W.length) :
    ∀ a ∈ Y, ∃ j, s ≤ j ∧ j < s + Y.length ∧ W[j]? = some a := by
  intro a ha
  have hYpos : 0 < Y.length := List.length_pos_iff.mpr hY
  have hWlen : W.length = X.length + r * Y.length := by
    rw [hw, List.length_append, replicate_flatten_length]
  obtain ⟨idx, hidx, hYidx⟩ := List.mem_iff_getElem.mp ha
  let rem := (s - X.length) % Y.length
  have hrem : rem < Y.length := Nat.mod_lt _ hYpos
  let d := if rem ≤ idx then idx - rem else Y.length - rem + idx
  have hd : d < Y.length := by dsimp [d]; split_ifs <;> omega
  refine ⟨s + d, by omega, by omega, ?_⟩
  rw [hw, List.getElem?_append_right (by omega)]
  have hlt : s + d - X.length < r * Y.length := by omega
  rw [replicate_flatten_getElem?_mod hY hlt]
  have hmod : (s + d - X.length) % Y.length = idx := by
    have h1 : s + d - X.length = (s - X.length) + d := by omega
    rw [h1, Nat.add_mod]
    change (rem + d % Y.length) % Y.length = idx
    rw [Nat.mod_eq_of_lt hd]
    dsimp [d]
    split_ifs with hle
    · rw [show rem + (idx - rem) = idx by omega, Nat.mod_eq_of_lt hidx]
    · rw [show rem + (Y.length - rem + idx) = idx + Y.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
  rw [hmod, List.getElem?_eq_getElem hidx, hYidx]

/-- Any `(r + 1)`-th power suffix of `floorSeq m n` (with `r ≥ 1`) has every
root letter at least `r`. -/
theorem floorSeq_power_letter_bound {m n r : ℕ} {X Y : List ℤ}
    (_hr : 1 ≤ r) (hY : Y ≠ [])
    (hw : floorSeq m n = X ++ (List.replicate (r + 1) Y).flatten) :
    ∀ a ∈ Y, Int.ofNat r ≤ a := by
  intro a ha
  obtain ⟨U, V, rfl⟩ := List.append_of_mem ha
  have hrot : (List.replicate (r + 1) (U ++ a :: V)).flatten =
      U ++ (List.replicate r ((a :: V) ++ U)).flatten ++ a :: V := by
    rw [replicate_flatten_succ_right, show U ++ a :: V = U ++ (a :: V) by rfl]
    have h1 := rotate_power_append U (a :: V) r
    simpa [List.append_assoc] using congrArg (· ++ (a :: V)) h1
  rw [hrot] at hw
  let Z := (a :: V) ++ U
  have hZne : Z ≠ [] := by simp [Z]
  have hZlen : Z.length = (U ++ a :: V).length := by simp [Z]; omega
  let P := X ++ U ++ (List.replicate r Z).flatten
  have hw2 : floorSeq m n = P ++ a :: V := by
    simpa [P, Z, List.append_assoc] using hw
  have hlen : n = P.length + (a :: V).length := by
    have := congrArg List.length hw2
    rw [floorSeq_length, List.length_append] at this
    exact this
  have hPlt : P.length < n := by simp at hlen; omega
  have hPeq : floorSeq m P.length = P := by
    have h1 := floorSeq_take (m := m) (show P.length ≤ n by omega)
    rw [hw2, List.take_append_of_le_length le_rfl, List.take_length] at h1
    exact h1.symm
  have hrk : r ≤ k (floorSeq m P.length) := by
    rw [hPeq]
    exact le_csSup (bddAbove_exponents P) ⟨X ++ U, Z, hZne, rfl⟩
  have hget1 := floorSeq_getElem? (m := m) hPlt
  have hget2 : (floorSeq m n)[P.length]? = some a := by
    rw [hw2, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rw [hget1] at hget2
  have haeq := Option.some.inj hget2
  rw [← haeq]
  exact Int.ofNat_le.mpr (le_trans hrk (Nat.le_max_right m _))

/-- A level-`m` block `B` with its trailing glue-concatenation suffix `G`. -/
structure IsFloorBlock (m : ℕ) (B G : List ℤ) : Prop where
  isPrefix : B = floorSeq m B.length
  ne_nil : B ≠ []
  head_eq : B[0]? = some (Int.ofNat m)
  k_le : k B ≤ m
  g_ne_nil : G ≠ []
  g_gt : ∀ x ∈ G, Int.ofNat m < x
  split : ∃ P : List ℤ, B = P ++ [Int.ofNat m] ++ G
  unique_run : ∀ i, i + G.length ≤ B.length →
    (∀ u < G.length, ∃ x, B[i + u]? = some x ∧ Int.ofNat m < x) →
    i + G.length = B.length

private theorem floorSeq_initial_const (m : ℕ) :
    ∀ j ≤ m + 1, floorSeq m j = List.replicate j (Int.ofNat m) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j ≤ m := by omega
    rw [floorSeq, ih (by omega)]
    have hk : k (List.replicate j (Int.ofNat m)) ≤ m := by
      exact (k_le_length _).trans (by simpa only [List.length_replicate] using hj')
    rw [Nat.max_eq_left hk, List.replicate_succ']

/-- Base block `B₂ = m^{m+1} ++ [m + 1]` with `G₂ = [m + 1] = floorSeq (m + 1) 1`. -/
theorem base_floorBlock {m : ℕ} (hm : 2 ≤ m) :
    IsFloorBlock m (floorSeq m (m + 2)) (floorSeq (m + 1) 1) := by
  have h1 : floorSeq m (m + 1) = List.replicate (m + 1) (Int.ofNat m) :=
    floorSeq_initial_const m (m + 1) le_rfl
  have hk1 : k (floorSeq m (m + 1)) = m + 1 := by
    apply le_antisymm
    · have := k_le_length (floorSeq m (m + 1))
      rw [floorSeq_length] at this
      exact this
    · apply le_csSup (bddAbove_exponents _)
      refine ⟨[], [Int.ofNat m], by simp, ?_⟩
      rw [h1]
      simp
  have hB2 : floorSeq m (m + 2) =
      List.replicate (m + 1) (Int.ofNat m) ++ [Int.ofNat (m + 1)] := by
    rw [show m + 2 = (m + 1) + 1 by omega, floorSeq, hk1, Nat.max_eq_right (by omega), h1]
  have hG2 : floorSeq (m + 1) 1 = [Int.ofNat (m + 1)] := by
    simp [floorSeq, k_nil_eq_zero]
  have hk2 : k (floorSeq m (m + 2)) = 1 := by
    rw [hB2]
    have hnot : Int.ofNat (m + 1) ∉ List.replicate (m + 1) (Int.ofNat m) := by
      simp [List.mem_replicate]
    simpa using k_one_after_absent_in_half [] (List.replicate (m + 1) (Int.ofNat m))
      (Int.ofNat (m + 1)) (by simp) hnot
  refine ⟨by rw [floorSeq_length], ?_, floorSeq_zero_getElem? m (by omega), by omega,
    by rw [hG2]; simp, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [floorSeq_length] at this
    simp only [List.length_nil] at this
    omega
  · intro x hx
    rw [hG2] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Int.ofNat_lt.mpr (by omega)
  · refine ⟨List.replicate m (Int.ofNat m), ?_⟩
    rw [hB2, hG2, List.replicate_succ']
  · intro i hi hrun
    rw [hG2] at hi hrun ⊢
    rw [floorSeq_length] at hi ⊢
    simp only [List.length_singleton] at hi hrun ⊢
    obtain ⟨x, hx, hgt⟩ := hrun 0 (by omega)
    simp only [Nat.add_zero] at hx
    by_cases hlt : i < m + 1
    · rw [hB2, List.getElem?_append_left (by simp; omega)] at hx
      rw [List.getElem?_replicate] at hx
      simp only [ite_eq_left hlt, Option.some.injEq] at hx
      subst x
      exact (lt_irrefl _ hgt).elim
    · omega

private theorem unique_run_rep_append {m q r : ℕ} {B G : List ℤ}
    (hB : IsFloorBlock m B G) (hr : r < B.length)
    {W : List ℤ} (hW : W = (List.replicate q B).flatten ++ B.take r)
    {i : ℕ} (hi : i + G.length ≤ W.length)
    (hrun : ∀ u < G.length, ∃ x, W[i + u]? = some x ∧ Int.ofNat m < x) :
    ∃ t < q, i + G.length = (t + 1) * B.length := by
  have hBpos : 0 < B.length := List.length_pos_iff.mpr hB.ne_nil
  have hGpos : 0 < G.length := List.length_pos_iff.mpr hB.g_ne_nil
  have hWlen : W.length = q * B.length + r := by
    rw [hW, List.length_append, replicate_flatten_length, List.length_take, Nat.min_eq_left hr.le]
  have hWget : ∀ j < W.length, W[j]? = B[j % B.length]? := by
    intro j hj
    rw [hW]
    by_cases hlt : j < q * B.length
    · rw [List.getElem?_append_left (by rw [replicate_flatten_length]; exact hlt)]
      exact replicate_flatten_getElem?_mod hB.ne_nil hlt
    · rw [List.getElem?_append_right (by rw [replicate_flatten_length]; omega)]
      have hsub : j - q * B.length < r := by omega
      rw [replicate_flatten_length, List.getElem?_take_of_lt hsub]
      have hmod : j % B.length = j - q * B.length := by
        have heq : j = (j - q * B.length) + q * B.length := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
  let t := i / B.length
  let a := i % B.length
  have ha : a < B.length := Nat.mod_lt i hBpos
  have hdiv : i = t * B.length + a := by
    have := Nat.div_add_mod i B.length
    rw [Nat.mul_comm] at this
    dsimp [t, a]; omega
  have ha_ne : a ≠ 0 := by
    intro ha0
    obtain ⟨x, hx, hgt⟩ := hrun 0 hGpos
    rw [Nat.add_zero, hWget i (by omega)] at hx
    change B[a]? = some x at hx
    rw [ha0, hB.head_eq] at hx
    have := Option.some.inj hx
    omega
  have ha_fit : a + G.length ≤ B.length := by
    by_contra! hgt
    let u := B.length - a
    have hu : u < G.length := by omega
    obtain ⟨x, hx, hmgt⟩ := hrun u hu
    rw [hWget (i + u) (by omega)] at hx
    have hmod : (i + u) % B.length = 0 := by
      have : i + u = (t + 1) * B.length := by
        rw [hdiv, Nat.succ_mul]; omega
      rw [this, Nat.mul_mod_left]
    rw [hmod, hB.head_eq] at hx
    have := Option.some.inj hx
    omega
  have hBrun : ∀ u < G.length, ∃ x, B[a + u]? = some x ∧ Int.ofNat m < x := by
    intro u hu
    obtain ⟨x, hx, hgt⟩ := hrun u hu
    rw [hWget (i + u) (by omega)] at hx
    have hmod : (i + u) % B.length = a + u := by
      have : i + u = (a + u) + t * B.length := by rw [hdiv]; omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hx
    exact ⟨x, hx, hgt⟩
  have hEnd := hB.unique_run a ha_fit hBrun
  have hEq : i + G.length = (t + 1) * B.length := by
    rw [hdiv, Nat.succ_mul]; omega
  have htq : t < q := by
    have : (t + 1) * B.length < (q + 1) * B.length := by
      rw [Nat.succ_mul q]
      omega
    have hlt := Nat.lt_of_mul_lt_mul_right this
    omega
  exact ⟨t, htq, hEq⟩

/-- Core step lemma: inside `B^q ++ P` (`1 ≤ q ≤ m`, `P` a proper prefix of `B`),
the curling number capped below by `m` agrees with that of `P`. -/
private theorem block_step_eq {m q r : ℕ} {B G : List ℤ}
    (hm : 2 ≤ m) (hB : IsFloorBlock m B G) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hr : r < B.length)
    (hpref : floorSeq m (q * B.length + r) = (List.replicate q B).flatten ++ B.take r) :
    max m (k (floorSeq m (q * B.length + r))) = max m (k (B.take r)) := by
  set W := floorSeq m (q * B.length + r)
  set P := B.take r
  have hPlen : P.length = r := by simp [P, Nat.min_eq_left hr.le]
  have hWlen : W.length = q * B.length + r := floorSeq_length m _
  have hBpos : 0 < B.length := List.length_pos_iff.mpr hB.ne_nil
  have hGpos : 0 < G.length := List.length_pos_iff.mpr hB.g_ne_nil
  have hle : k P ≤ k W := by
    rw [hpref]
    exact suffix_k_le _ P
  apply le_antisymm _ (max_le_max_left m hle)
  by_cases hsmall : k W ≤ m
  · rw [Nat.max_eq_left hsmall]
    exact Nat.le_max_left m _
  have hbig : m + 1 ≤ k W := by omega
  rw [Nat.max_eq_right (by omega)]
  suffices hgoal : k W ≤ k P by exact le_trans hgoal (Nat.le_max_right m _)
  have hWne : W ≠ [] := by
    intro h; rw [h] at hWlen; simp at hWlen; nlinarith
  obtain ⟨X, Y, hYne, hXY⟩ := k_attained hWne
  set s := k W
  have hYpos : 0 < Y.length := List.length_pos_iff.mpr hYne
  by_cases hfit : s * Y.length ≤ P.length
  · have hlen := congrArg List.length (hpref.symm.trans hXY)
    simp only [List.length_append, replicate_flatten_length] at hlen
    have hdrop := congrArg (List.drop (q * B.length)) (hpref.symm.trans hXY)
    rw [← replicate_flatten_length B q, List.drop_left, replicate_flatten_length] at hdrop
    rw [List.drop_append_of_le_length (by omega)] at hdrop
    exact le_csSup (bddAbove_exponents P) ⟨X.drop (q * B.length), Y, hYne, hdrop⟩
  -- Otherwise `P.length < s * Y.length`.
  have hcross : r < s * Y.length := by omega
  have hXlen : X.length + s * Y.length = q * B.length + r := by
    have := congrArg List.length hXY
    rw [hWlen, List.length_append, replicate_flatten_length] at this
    exact this.symm
  -- Step 1: `Y.length < B.length`.
  have hYltB : Y.length < B.length := by
    have h1 : s * Y.length < (q + 1) * B.length := by rw [Nat.succ_mul]; omega
    have h2 : (q + 1) * B.length ≤ s * B.length := Nat.mul_le_mul_right B.length (by omega)
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)
  -- Step 2: `Int.ofNat m ∈ Y`.
  have hm_mem : Int.ofNat m ∈ Y := by
    have prevSize : (q - 1) * B.length + B.length = q * B.length := by
      rw [← Nat.succ_mul, show (q-1).succ = q by omega]
    by_contra hnot
    by_cases hr0 : r = 0
    · -- `P = []`, so `W = B^q`. Since `m ∉ Y`, `Y^s` cannot cross `(q-1)*|B|`.
      have hBstart : W[(q - 1) * B.length]? = some (Int.ofNat m) := by
        rw [hpref, List.getElem?_append_left (by rw [replicate_flatten_length]; omega)]
        rw [replicate_flatten_getElem?_mod hB.ne_nil (by omega), Nat.mul_mod_left]
        exact hB.head_eq
      have hfitsB : s * Y.length ≤ B.length := by
        by_contra! hgt
        have hidx_ge : X.length ≤ (q - 1) * B.length := by
          have : (q - 1) * B.length + B.length = q * B.length := by
            rw [← Nat.succ_mul, show (q-1).succ = q by omega]
          omega
        have hget : W[(q - 1) * B.length]? =
            Y[((q - 1) * B.length - X.length) % Y.length]? := by
          rw [hXY, List.getElem?_append_right hidx_ge]
          exact replicate_flatten_getElem?_mod hYne (by omega)
        rw [hBstart] at hget
        exact hnot (List.mem_of_getElem? hget.symm)
      have hBq : (List.replicate q B).flatten =
          (List.replicate (q - 1) B).flatten ++ B := by
        have := replicate_flatten_succ_right B (q - 1)
        rwa [Nat.sub_add_cancel hq1] at this
      have hW' : (List.replicate (q - 1) B).flatten ++ B =
          X ++ (List.replicate s Y).flatten := by
        have hPnil : P = [] := by simp [P, hr0]
        simpa [hPnil, hBq] using hpref.symm.trans hXY
      have hdrop := congrArg (List.drop ((q - 1) * B.length)) hW'
      have hq1len : (q - 1) * B.length + B.length = q * B.length := by
        rw [← Nat.succ_mul, show (q-1).succ = q by omega]
      rw [← replicate_flatten_length B (q-1), List.drop_left, replicate_flatten_length,
        List.drop_append_of_le_length (by omega)] at hdrop
      have hsB : s ≤ k B := le_csSup (bddAbove_exponents B) ⟨_, Y, hYne, hdrop⟩
      have := hB.k_le
      omega
    · -- `r > 0`, so `W[q * B.length]? = some m`, which lies inside `Y^s`.
      have hPstart : W[q * B.length]? = some (Int.ofNat m) := by
        rw [hpref, List.getElem?_append_right (by rw [replicate_flatten_length]),
          replicate_flatten_length, Nat.sub_self, List.getElem?_take_of_lt (by omega)]
        exact hB.head_eq
      have hget : W[q * B.length]? = Y[(q * B.length - X.length) % Y.length]? := by
        rw [hXY, List.getElem?_append_right (by omega)]
        exact replicate_flatten_getElem?_mod hYne (by omega)
      rw [hPstart] at hget
      exact hnot (List.mem_of_getElem? hget.symm)
  -- Step 3: `s = m + 1`.
  have hs_eq : s = m + 1 := by
    have hbound := floorSeq_power_letter_bound (m := m) (n := q * B.length + r)
      (r := s - 1) (by omega) hYne (by rwa [Nat.sub_add_cancel (by omega)])
      (Int.ofNat m) hm_mem
    have : s - 1 ≤ m := Int.ofNat_le.mp hbound
    omega
  -- Step 4: Analyze `u = (m + 1) * Y.length - r`.
  set u := s * Y.length - r
  have hu_pos : 0 < u := by omega
  obtain ⟨Bpref, hBsplit⟩ := hB.split
  have hGlen_le_B : G.length < B.length := by
    have := congrArg List.length hBsplit
    simp at this
    omega
  -- Helper: any entry of `W` in `[q * |B| - |G|, q * |B|)` is `> m`.
  have hG_in_W : ∀ j, q * B.length - G.length ≤ j → j < q * B.length →
      ∃ x, W[j]? = some x ∧ Int.ofNat m < x := by
    intro j hj1 hj2
    have hBq : (List.replicate q B).flatten =
        (List.replicate (q - 1) B).flatten ++ B := by
      have := replicate_flatten_succ_right B (q - 1)
      rwa [Nat.sub_add_cancel hq1] at this
    have hq1len : (q - 1) * B.length + B.length = q * B.length := by
      rw [← Nat.succ_mul, show (q-1).succ = q by omega]
    have hBprefLen : Bpref.length + 1 + G.length = B.length := by
      have := congrArg List.length hBsplit
      simp at this
      omega
    have hend : W[j]? = G[j - (q * B.length - G.length)]? := by
      rw [hpref, List.getElem?_append_left (by rw [replicate_flatten_length]; omega),
        hBq, List.getElem?_append_right (by rw [replicate_flatten_length]; omega),
        replicate_flatten_length]
      conv_lhs => arg 1; rw [hBsplit]
      rw [List.getElem?_append_right (by simp only [List.length_append,List.length_singleton]; omega)]
      congr 1
      simp only [List.length_append,List.length_singleton]
      omega
    have hidx : j - (q * B.length - G.length) < G.length := by omega
    exact ⟨_,hend.trans (List.getElem?_eq_getElem hidx),hB.g_gt _ (List.getElem_mem hidx)⟩
  -- Case 1: `u < Y.length` and `u ≤ G.length`.
  by_cases hcase1 : u < Y.length ∧ u ≤ G.length
  · rcases hcase1 with ⟨hu_ltY, hu_leG⟩
    let U := Y.take u
    let V := Y.drop u
    have hUV : U ++ V = Y := List.take_append_drop u Y
    have hUlen : U.length = u := by simp [U, Nat.min_eq_left hu_ltY.le]
    have hVlen : V.length = Y.length - u := by simp [V]
    have hVpos : 0 < V.length := by omega
    have hrot : (List.replicate s Y).flatten =
        U ++ ((List.replicate m (V ++ U)).flatten ++ V) := by
      rw [hs_eq, ← hUV, replicate_flatten_succ_right]
      have h1 := rotate_power_append U V m
      simpa [List.append_assoc] using congrArg (· ++ V) h1
    have hTailLen : ((List.replicate m (V ++ U)).flatten ++ V).length = P.length := by
      rw [List.length_append,replicate_flatten_length,show (V ++ U).length = Y.length by
        rw [List.length_append,hVlen,hUlen]; omega,hVlen,hPlen]
      have hmul : (m + 1) * Y.length = m * Y.length + Y.length := Nat.succ_mul _ _
      rw [← hs_eq] at hmul
      omega
    have hSplitEq : (List.replicate q B).flatten ++ P =
        (X ++ U) ++ ((List.replicate m (V ++ U)).flatten ++ V) := by
      simpa [hrot, List.append_assoc] using hpref.symm.trans hXY
    have hPeq : P = (List.replicate m (V ++ U)).flatten ++ V :=
      (List.append_inj_right' hSplitEq hTailLen.symm)
    have hBqEq : (List.replicate q B).flatten = X ++ U :=
      (List.append_inj_left' hSplitEq hTailLen.symm)
    -- `U[0]?` is inside `G`, hence `> m`.
    have hU0_idx : q * B.length - u < q * B.length := by omega
    obtain ⟨c, hcW, hcm⟩ := hG_in_W (q * B.length - u) (by omega) hU0_idx
    have hU0 : U[0]? = some c := by
      rw [hpref, List.getElem?_append_left (by rw [replicate_flatten_length]; omega),
        hBqEq] at hcW
      have hXUlen : X.length + u = q * B.length := by
        have := congrArg List.length hBqEq
        rw [replicate_flatten_length, List.length_append, hUlen] at this
        omega
      rw [List.getElem?_append_right (by omega), show q * B.length - u - X.length = 0 by omega] at hcW
      exact hcW
    -- `P = V ++ U ++ ...`, and `P = floorSeq m r`, so `P[V.length]? = some (max m (k V))`.
    have hP_head : P = V ++ U ++ ((List.replicate (m - 1) (V ++ U)).flatten ++ V) := by
      rw [hPeq]
      have hrep : (List.replicate m (V ++ U)).flatten =
          (V ++ U) ++ (List.replicate (m - 1) (V ++ U)).flatten := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ, List.flatten_cons]
      rw [hrep, List.append_assoc]
    have hVltR : V.length < r := by
      have := congrArg List.length hP_head
      simp [hPlen, hUlen] at this
      omega
    have hP_is_floor : P = floorSeq m r := by
      dsimp [P]
      rw [hB.isPrefix]
      exact floorSeq_take (by omega)
    have hV_is_floor : V = floorSeq m V.length := by
      have h1 := congrArg (List.take V.length) hP_head
      rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length,
        hP_is_floor, floorSeq_take hVltR.le] at h1
      exact h1.symm
    have hP_at_V : P[V.length]? = some c := by
      rw [hP_head, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by omega)]
      exact hU0
    have hP_at_V' : P[V.length]? = some (Int.ofNat (max m (k V))) := by
      rw [hP_is_floor, floorSeq_getElem? hVltR, hV_is_floor]
      rw [floorSeq_length]
    rw [hP_at_V'] at hP_at_V
    have hceq := Option.some.inj hP_at_V
    rw [← hceq] at hcm
    have hkV : m + 1 ≤ k V := by
      have : m < max m (k V) := Int.ofNat_lt.mp hcm
      omega
    have hkVP : k V ≤ k P := by
      rw [hPeq]
      exact suffix_k_le _ V
    omega
  -- Case 2a: `Y.length ≤ G.length` and `Y.length ≤ u`.
  by_cases hcase2a : Y.length ≤ G.length ∧ Y.length ≤ u
  · rcases hcase2a with ⟨hYleG, hYleu⟩
    have hXs : X.length ≤ q * B.length - Y.length := by omega
    have hSend : (q * B.length - Y.length) + Y.length ≤ W.length := by omega
    obtain ⟨j, hj1, hj2, hWj⟩ := mem_of_interval_in_replicate hYne hXY hXs hSend
      (Int.ofNat m) hm_mem
    obtain ⟨x, hWx, hxm⟩ := hG_in_W j (by omega) (by omega)
    rw [hWj] at hWx
    have := Option.some.inj hWx
    omega
  -- Case 2b: `G.length ≤ u` and `G.length < Y.length`.
  have hGleU : G.length ≤ u := by omega
  have hGltY : G.length < Y.length := by omega
  by_cases hrY : Y.length ≤ r
  · -- Shift `[q*|B| - |G|, q*|B|)` right by `|Y|`.
    have hshift : ∀ t < G.length, ∃ x,
        W[(q * B.length - G.length + Y.length) + t]? = some x ∧ Int.ofNat m < x := by
      intro t ht
      obtain ⟨x, hx, hxm⟩ := hG_in_W (q * B.length - G.length + t) (by omega) (by omega)
      refine ⟨x, ?_, hxm⟩
      have hidx1 : X.length ≤ q * B.length - G.length + t := by omega
      have hidx2 : X.length ≤ q * B.length - G.length + Y.length + t := by omega
      have hlt1 : q * B.length - G.length + t - X.length < s * Y.length := by omega
      have hlt2 : q * B.length - G.length + Y.length + t - X.length < s * Y.length := by omega
      rw [hXY, List.getElem?_append_right hidx1,
        replicate_flatten_getElem?_mod hYne hlt1] at hx
      rw [hXY, List.getElem?_append_right hidx2,
        replicate_flatten_getElem?_mod hYne hlt2]
      have hmod : (q * B.length - G.length + Y.length + t - X.length) % Y.length =
          (q * B.length - G.length + t - X.length) % Y.length := by
        have : q * B.length - G.length + Y.length + t - X.length =
            (q * B.length - G.length + t - X.length) + Y.length := by omega
        rw [this, Nat.add_mod_right]
      rwa [hmod]
    obtain ⟨t, htq, hteq⟩ := unique_run_rep_append hB hr hpref
      (i := q * B.length - G.length + Y.length) (by omega) hshift
    have h1 : (t + 1) * B.length ≤ q * B.length := Nat.mul_le_mul_right B.length htq
    omega
  · -- `r < Y.length`: shift `[q*|B| - |G|, q*|B|)` left by `|Y|`.
    have hrltY : r < Y.length := by omega
    have hfitL : G.length + Y.length ≤ u := by
      have : s * Y.length = (m + 1) * Y.length := by rw [hs_eq]
      have : 2 * Y.length ≤ m * Y.length := Nat.mul_le_mul_right Y.length hm
      have : (m + 1) * Y.length = m * Y.length + Y.length := by rw [Nat.succ_mul]
      omega
    have hshift : ∀ t < G.length, ∃ x,
        W[(q * B.length - G.length - Y.length) + t]? = some x ∧ Int.ofNat m < x := by
      intro t ht
      obtain ⟨x, hx, hxm⟩ := hG_in_W (q * B.length - G.length + t) (by omega) (by omega)
      refine ⟨x, ?_, hxm⟩
      have hidx1 : X.length ≤ q * B.length - G.length + t := by omega
      have hidx2 : X.length ≤ q * B.length - G.length - Y.length + t := by omega
      have hlt1 : q * B.length - G.length + t - X.length < s * Y.length := by omega
      have hlt2 : q * B.length - G.length - Y.length + t - X.length < s * Y.length := by omega
      rw [hXY, List.getElem?_append_right hidx1,
        replicate_flatten_getElem?_mod hYne hlt1] at hx
      rw [hXY, List.getElem?_append_right hidx2,
        replicate_flatten_getElem?_mod hYne hlt2]
      have hmod : (q * B.length - G.length + t - X.length) % Y.length =
          (q * B.length - G.length - Y.length + t - X.length) % Y.length := by
        have : q * B.length - G.length + t - X.length =
            (q * B.length - G.length - Y.length + t - X.length) + Y.length := by omega
        rw [this, Nat.add_mod_right]
      rwa [← hmod]
    obtain ⟨t, htq, hteq⟩ := unique_run_rep_append hB hr hpref
      (i := q * B.length - G.length - Y.length) (by omega) hshift
    have h1 : (t + 1) * B.length = q * B.length - Y.length := by omega
    have h2 : (t + 1) * B.length < q * B.length := by omega
    have h3 : t + 1 < q := Nat.lt_of_mul_lt_mul_right h2
    have h4 : (t + 1) * B.length + B.length ≤ q * B.length := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right B.length h3
    omega

/-- Block repetition: every level-`m` block `B` (`m ≥ 2`) repeats `m + 1` times
at the start of `floorSeq m`. -/
theorem floorBlock_repeat {m : ℕ} {B G : List ℤ} (hm : 2 ≤ m) (hB : IsFloorBlock m B G) :
    floorSeq m ((m + 1) * B.length) = (List.replicate (m + 1) B).flatten := by
  have hBpos : 0 < B.length := List.length_pos_iff.mpr hB.ne_nil
  have hmain : ∀ n ≤ m * B.length,
      floorSeq m (B.length + n) =
        (List.replicate (1 + n / B.length) B).flatten ++ B.take (n % B.length) := by
    intro n hn
    induction n with
    | zero =>
      simpa only [Nat.add_zero,Nat.zero_div,Nat.zero_mod,List.take_zero,List.append_nil,List.replicate_one,List.flatten_singleton] using hB.isPrefix.symm
    | succ n ih =>
      have hprev := ih (by omega)
      set q := 1 + n / B.length
      set r := n % B.length
      have hr : r < B.length := Nat.mod_lt n hBpos
      have hdiv : B.length + n = q * B.length + r := by
        have := Nat.div_add_mod n B.length
        rw [Nat.mul_comm] at this
        dsimp [q, r]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hqm : q ≤ m := by
        have hlt : n < m * B.length := by omega
        have : n / B.length < m := (Nat.div_lt_iff_lt_mul hBpos).mpr hlt
        omega
      have hpref : floorSeq m (q * B.length + r) = (List.replicate q B).flatten ++ B.take r := by
        rwa [← hdiv]
      have hstep := block_step_eq (q := q) hm hB (Nat.le_add_right 1 _) hqm hr hpref
      have hnext_val : Int.ofNat (max m (k (B.take r))) = B[r]'hr := by
        have h1 : B[r]? = some (Int.ofNat (max m (k (B.take r)))) := by
          have h2 : B.take r = floorSeq m r := by
            rw [hB.isPrefix]; exact floorSeq_take hr.le
          rw [h2, hB.isPrefix, floorSeq_getElem? hr]
        rw [List.getElem?_eq_getElem hr] at h1
        exact (Option.some.inj h1).symm
      rw [show B.length + (n + 1) = (q * B.length + r) + 1 by omega, floorSeq, hstep,
        hnext_val, hpref, List.append_assoc]
      by_cases hwrap : r + 1 = B.length
      · have htake : B.take r ++ [B[r]'hr] = B := by
          have := List.take_succ_eq_append_getElem hr
          rw [hwrap, List.take_length] at this
          exact this.symm
        rw [htake]
        have hdiv' : (n + 1) / B.length = n / B.length + 1 := by
          have : n + 1 = (n / B.length + 1) * B.length := by
            have := Nat.div_add_mod n B.length
            rw [Nat.mul_comm] at this
            rw [Nat.succ_mul]; omega
          rw [this, Nat.mul_div_cancel _ hBpos]
        have hmod' : (n + 1) % B.length = 0 := by
          have : n + 1 = (n / B.length + 1) * B.length := by
            have := Nat.div_add_mod n B.length
            rw [Nat.mul_comm] at this
            rw [Nat.succ_mul]; omega
          rw [this, Nat.mul_mod_left]
        rw [hdiv', hmod', List.take_zero, List.append_nil,
          show 1 + (n / B.length + 1) = q + 1 by dsimp [q]; omega,
          replicate_flatten_succ_right]
      · have hr1 : r + 1 < B.length := by omega
        have htake : B.take r ++ [B[r]'hr] = B.take (r + 1) :=
          (List.take_succ_eq_append_getElem hr).symm
        rw [htake]
        have hdiv' : (n + 1) / B.length = n / B.length := by
          have : n + 1 = (r + 1) + (n / B.length) * B.length := by
            have := Nat.div_add_mod n B.length
            rw [Nat.mul_comm] at this; omega
          rw [this, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hr1, Nat.zero_add]
        have hmod' : (n + 1) % B.length = r + 1 := by
          have : n + 1 = (r + 1) + (n / B.length) * B.length := by
            have := Nat.div_add_mod n B.length
            rw [Nat.mul_comm] at this; omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
        rw [hdiv', hmod']
  have h := hmain (m * B.length) le_rfl
  rw [show B.length + m * B.length = (m + 1) * B.length by rw [Nat.succ_mul]; omega,
    Nat.mul_div_cancel _ hBpos, Nat.mul_mod_left, List.take_zero, List.append_nil,
    Nat.add_comm 1 m] at h
  exact h

/-- During the glue string after `B^{m+1}`, every output `≥ m + 1` matches the
next letter of `floorSeq (m + 1)`. -/
private theorem glue_output_eq {m n : ℕ} {A T : List ℤ}
    (hW : floorSeq m n = A ++ [Int.ofNat m] ++ T)
    (_hT : ∀ x ∈ T, Int.ofNat m < x)
    (hhigh : m + 1 ≤ k (floorSeq m n)) :
    max m (k (floorSeq m n)) = max (m + 1) (k T) := by
  rw [Nat.max_eq_right (by omega)]
  have hle : k T ≤ k (floorSeq m n) := by
    rw [hW]
    exact suffix_k_le _ T
  apply le_antisymm _ (Nat.max_le.mpr ⟨hhigh, hle⟩)
  by_cases h1 : k (floorSeq m n) = m + 1
  · rw [h1]; exact Nat.le_max_left _ _
  have hge2 : m + 2 ≤ k (floorSeq m n) := by omega
  have hne : floorSeq m n ≠ [] := by
    intro h; rw [h, k_nil_eq_zero] at hhigh; omega
  obtain ⟨X, Y, hYne, hXY⟩ := k_attained hne
  have hm_not : Int.ofNat m ∉ Y := by
    intro hm_in
    have hb := floorSeq_power_letter_bound (m := m) (n := n) (r := k (floorSeq m n) - 1)
      (by omega) hYne (by rwa [Nat.sub_add_cancel (by omega)]) (Int.ofNat m) hm_in
    have : k (floorSeq m n) - 1 ≤ m := Int.ofNat_le.mp hb
    omega
  have hfit : k (floorSeq m n) * Y.length ≤ T.length := by
    by_contra! hgt
    have hXlen : X.length + k (floorSeq m n) * Y.length = A.length + 1 + T.length := by
      have := congrArg List.length (hW.symm.trans hXY)
      simp at this
      omega
    have hget1 : (floorSeq m n)[A.length]? = some (Int.ofNat m) := by
      rw [hW, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have hget2 : (floorSeq m n)[A.length]? =
        Y[(A.length - X.length) % Y.length]? := by
      rw [hXY, List.getElem?_append_right (by omega)]
      exact replicate_flatten_getElem?_mod hYne (by omega)
    rw [hget1] at hget2
    exact hm_not (List.mem_of_getElem? hget2.symm)
  have hdrop := congrArg (List.drop (A.length + 1)) (hW.symm.trans hXY)
  have hXle : A.length + 1 ≤ X.length := by
    have := congrArg List.length (hW.symm.trans hXY)
    simp at this
    omega
  have hAlen : A.length + 1 = (A ++ [Int.ofNat m]).length := by simp
  rw [hAlen,List.drop_left,← hAlen,List.drop_append_of_le_length hXle] at hdrop
  have hkT : k (floorSeq m n) ≤ k T :=
    le_csSup (bddAbove_exponents T) ⟨X.drop (A.length + 1), Y, hYne, hdrop⟩
  exact le_trans hkT (Nat.le_max_right _ _)

/-- When a nonempty glue string `S` after `B^{m+1}` ends with `k ≤ m`,
`B' = B^{m+1} ++ S` and `G' = G ++ S` form the next level-`m` block. -/
private theorem next_floorBlock {m t : ℕ} {B G S : List ℤ}
    (hB : IsFloorBlock m B G) (ht : 1 ≤ t) (hSlen : S.length = t)
    (hSgt : ∀ x ∈ S, Int.ofNat m < x)
    (hB' : floorSeq m ((m + 1) * B.length + t) = (List.replicate (m + 1) B).flatten ++ S)
    (hk : k (floorSeq m ((m + 1) * B.length + t)) ≤ m) :
    IsFloorBlock m (floorSeq m ((m + 1) * B.length + t)) (G ++ S) := by
  set B' := floorSeq m ((m + 1) * B.length + t)
  have hBpos : 0 < B.length := List.length_pos_iff.mpr hB.ne_nil
  have hGpos : 0 < G.length := List.length_pos_iff.mpr hB.g_ne_nil
  have hB'len : B'.length = (m + 1) * B.length + t := floorSeq_length m _
  obtain ⟨P, hP⟩ := hB.split
  have hPlen : P.length + 1 + G.length = B.length := by
    have := congrArg List.length hP; simp at this; omega
  have hsplit : B' = ((List.replicate m B).flatten ++ P) ++ [Int.ofNat m] ++ (G ++ S) := by
    rw [hB', replicate_flatten_succ_right, hP]
    simp [List.append_assoc]
  refine ⟨by rw [floorSeq_length], ?_, floorSeq_zero_getElem? m (by omega), hk,
    by intro h; simp [hB.g_ne_nil] at h, ?_, ⟨(List.replicate m B).flatten ++ P, hsplit⟩, ?_⟩
  · intro h; rw [h] at hB'len; simp at hB'len; omega
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hB.g_gt x hx
    · exact hSgt x hx
  · intro i hi hrun
    have hGSlen : (G ++ S).length = G.length + t := by simp [hSlen]
    rw [hGSlen, hB'len] at hi ⊢
    -- First show `i` cannot lie before `m * B.length + P.length + 1`.
    have hi_ge : m * B.length + P.length + 1 ≤ i := by
      by_contra! hlt
      -- Case A: `i < m * B.length` or `i + G.length ≤ (m + 1) * B.length`.
      -- In fact `i + G.length < (m + 1) * B.length` OR `i ≤ m * B.length + P.length < i + (G.length + t)`.
      by_cases hcross : i ≤ m * B.length + P.length ∧ m * B.length + P.length < i + (G.length + t)
      · let u := m * B.length + P.length - i
        obtain ⟨x, hx, hxm⟩ := hrun u (by rw [hGSlen]; omega)
        have heq : i + u = m * B.length + P.length := by omega
        have hidx : m * B.length + P.length = ((List.replicate m B).flatten ++ P).length := by simp
        rw [heq,hidx,hsplit,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self] at hx
        change some (Int.ofNat m) = some x at hx
        exact (ne_of_lt hxm) (Option.some.inj hx)
      · -- So `i + G.length + t ≤ m * B.length + P.length`!
        have hbound : i + G.length + t ≤ m * B.length + P.length := by omega
        -- Look at `[i, i + G.length)` inside `B^{m+1}`:
        have hW : (List.replicate (m + 1) B).flatten =
            (List.replicate (m + 1) B).flatten ++ B.take 0 := by simp
        have hrun1 : ∀ u < G.length, ∃ x,
            ((List.replicate (m + 1) B).flatten)[i + u]? = some x ∧ Int.ofNat m < x := by
          intro u hu
          obtain ⟨x, hx, hxm⟩ := hrun u (by rw [hGSlen]; omega)
          rw [hB', List.getElem?_append_left (by rw [replicate_flatten_length]; rw [Nat.succ_mul]; omega)] at hx
          exact ⟨x, hx, hxm⟩
        obtain ⟨k1, hk1, heq1⟩ := unique_run_rep_append hB hBpos hW
          (i := i) (by rw [replicate_flatten_length, Nat.succ_mul]; omega) hrun1
        -- Now look at `[i + 1, i + 1 + G.length)` ALSO inside `B^{m+1}`!
        have hrun2 : ∀ u < G.length, ∃ x,
            ((List.replicate (m + 1) B).flatten)[(i + 1) + u]? = some x ∧ Int.ofNat m < x := by
          intro u hu
          obtain ⟨x, hx, hxm⟩ := hrun (u + 1) (by rw [hGSlen]; omega)
          rw [show i + (u + 1) = (i + 1) + u by omega,
            hB', List.getElem?_append_left (by rw [replicate_flatten_length, Nat.succ_mul]; omega)] at hx
          exact ⟨x, hx, hxm⟩
        obtain ⟨k2, hk2, heq2⟩ := unique_run_rep_append hB hBpos hW
          (i := i + 1) (by rw [replicate_flatten_length, Nat.succ_mul]; omega) hrun2
        -- Wait: `(k2 + 1) * B.length = (k1 + 1) * B.length + 1`, impossible since `B.length ≥ 2`!
        have hBge2 : 2 ≤ B.length := by omega
        have hmul : (k2 + 1) * B.length = (k1 + 1) * B.length + 1 := by omega
        have hmod := congrArg (· % B.length) hmul
        rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    have : (m + 1) * B.length = m * B.length + B.length := by rw [Nat.succ_mul]
    omega

/-- Glue embedding: for every `m ≥ 2` and every `J : ℕ`, `floorSeq (m + 1) J`
occurs as a suffix of `floorSeq m n` for some `n`. -/
theorem floorSeq_embeds_next {m : ℕ} (hm : 2 ≤ m) (J : ℕ) :
    ∃ n : ℕ, ∃ A : List ℤ, floorSeq m n = A ++ floorSeq (m + 1) J := by
  by_cases hJ0 : J = 0
  · exact ⟨0, [], by simp [hJ0, floorSeq]⟩
  have hmain : ∀ d : ℕ, ∀ B G : List ℤ, ∀ g : ℕ,
      IsFloorBlock m B G → G = floorSeq (m + 1) g → g + d = J →
      ∃ n : ℕ, ∃ A : List ℤ, floorSeq m n = A ++ floorSeq (m + 1) J := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro B G g hB hG hgd
      by_cases hd0 : d = 0
      · subst hd0
        obtain ⟨P, hP⟩ := hB.split
        refine ⟨B.length, P ++ [Int.ofNat m], ?_⟩
        rw [← hB.isPrefix, hP, hG, Nat.add_zero]
        simp only [Nat.add_zero] at hgd
        rw [hgd]
      have hrep := floorBlock_repeat hm hB
      obtain ⟨P, hP⟩ := hB.split
      let base := (m + 1) * B.length
      have trace (t : ℕ) (hgt_all : ∀ u < t, m + 1 ≤ k (floorSeq m (base + u))) : ∀ u ≤ t, ∃ S : List ℤ, S.length = u ∧
          (∀ x ∈ S, Int.ofNat m < x) ∧
          floorSeq m (base + u) = (List.replicate (m + 1) B).flatten ++ S ∧
          G ++ S = floorSeq (m + 1) (g + u) := by
        intro u hu
        induction u with
        | zero => exact ⟨[], rfl, by simp, by simpa [base] using hrep, by simpa using hG⟩
        | succ u ihu =>
          obtain ⟨S, hSlen, hSgt, hW, hGS⟩ := ihu (by omega)
          have hWsplit : floorSeq m (base + u) =
              ((List.replicate m B).flatten ++ P) ++ [Int.ofNat m] ++ (G ++ S) := by
            rw [hW, replicate_flatten_succ_right, hP]; simp [List.append_assoc]
          have hGSgt : ∀ x ∈ G ++ S, Int.ofNat m < x := by
            intro x hx; simp only [List.mem_append] at hx
            rcases hx with hx | hx
            · exact hB.g_gt x hx
            · exact hSgt x hx
          have hout := glue_output_eq hWsplit hGSgt (hgt_all u (by omega))
          refine ⟨S ++ [Int.ofNat (max (m + 1) (k (G ++ S)))], by simp [hSlen], ?_, ?_, ?_⟩
          · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hSgt x hx
            · exact Int.ofNat_lt.mpr (by omega)
          · rw [show base + (u + 1) = (base + u) + 1 by omega, floorSeq, hout, hW,
              List.append_assoc]
          · rw [← List.append_assoc, hGS, show g + (u + 1) = (g + u) + 1 by omega, floorSeq]
      -- Check if any `t` with `1 ≤ t < d` has `k (floorSeq m (base + t)) ≤ m`.
      by_cases hstop : ∃ t, 1 ≤ t ∧ t < d ∧ k (floorSeq m (base + t)) ≤ m
      · classical
        let t := Nat.find hstop
        have ht_spec : 1 ≤ t ∧ t < d ∧ k (floorSeq m (base + t)) ≤ m := Nat.find_spec hstop
        have hgt_all : ∀ u < t, m + 1 ≤ k (floorSeq m (base + u)) := by
          intro u hu
          by_cases hu0 : u = 0
          · subst hu0
            rw [Nat.add_zero]
            exact le_csSup (bddAbove_exponents _) ⟨[], B, hB.ne_nil, hrep⟩
          · by_contra! hle
            have hmin := Nat.find_min hstop hu
            exact hmin ⟨by omega, by omega, by omega⟩
        obtain ⟨S, hSlen, hSgt, hW, hGS⟩ := trace t hgt_all t le_rfl
        have hB' := next_floorBlock hB ht_spec.1 hSlen hSgt hW ht_spec.2.2
        exact ih (d - t) (by omega) _ (G ++ S) (g + t) hB' hGS (by omega)
      · -- No early stop before `d`: trace all `d` steps directly!
        have hgt_all : ∀ u < d, m + 1 ≤ k (floorSeq m (base + u)) := by
          intro u hu
          by_cases hu0 : u = 0
          · subst hu0
            rw [Nat.add_zero]
            exact le_csSup (bddAbove_exponents _) ⟨[], B, hB.ne_nil, hrep⟩
          · by_contra! hle
            exact hstop ⟨u, by omega, hu, by omega⟩
        obtain ⟨S, _, _, hW, hGS⟩ := trace d hgt_all d le_rfl
        refine ⟨base + d, (List.replicate m B).flatten ++ P ++ [Int.ofNat m], ?_⟩
        rw [hW, replicate_flatten_succ_right, hP]
        simpa [hgd, List.append_assoc] using congrArg (((List.replicate m B).flatten ++ P ++ [Int.ofNat m]) ++ ·) hGS
  exact hmain (J - 1) (floorSeq m (m + 2)) (floorSeq (m + 1) 1) 1
    (base_floorBlock hm) rfl (by omega)

/-- For every `m ≥ 2` and every `d : ℕ`, `floorSeq m` attains a value at least `m + d`. -/
theorem floorSeq_unbounded_mem (d : ℕ) :
    ∀ m ≥ 2, ∃ n : ℕ, ∃ x ∈ floorSeq m n, Int.ofNat (m + d) ≤ x := by
  induction d with
  | zero =>
    intro m _
    refine ⟨1, Int.ofNat m, ?_, le_rfl⟩
    simp [floorSeq, k_nil_eq_zero]
  | succ d ih =>
    intro m hm
    obtain ⟨J, x, hx, hge⟩ := ih (m + 1) (by omega)
    obtain ⟨n, A, hA⟩ := floorSeq_embeds_next hm J
    refine ⟨n, x, ?_, ?_⟩
    · rw [hA]
      exact List.mem_append_right A hx
    · simpa [Nat.add_assoc, Nat.add_comm 1 d] using hge

/-- For every `m ≥ 2` and every `K : ℕ`, the floor-`m` curling sequence exceeds `K`. -/
theorem floorSeq_unbounded {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    ∃ j : ℕ, K < max m (k (floorSeq m j)) := by
  obtain ⟨n, x, hx, hge⟩ := floorSeq_unbounded_mem (K + 1) m hm
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
  have h1 := floorSeq_getElem? (m := m) (show j < n by rwa [floorSeq_length] at hj)
  rw [List.getElem?_eq_getElem hj, hget] at h1
  have hxEq := Option.some.inj h1
  rw [hxEq] at hge
  have hnat : m + (K + 1) ≤ max m (k (floorSeq m j)) := Int.ofNat_le.mp hge
  exact ⟨j, by omega⟩

end CurlingNumberPartial
