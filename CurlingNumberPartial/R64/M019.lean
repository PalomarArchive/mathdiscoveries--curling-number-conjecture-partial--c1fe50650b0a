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

@[expose] public section

namespace CurlingPartialR64.M019
open _root_.CurlingNumberPartial
namespace CurlingFreshSuffix

open CurlingNumberPartial
open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- The final d+1 letters occur for the first time at the end of W. -/
def FreshTail (W : List ℤ) (d : ℕ) : Prop :=
  d < W.length ∧ ∀ j < W.length-1, d ≤ j →
    ∃ a ≤ d, W[j-a]? ≠ W[W.length-1-a]?

private theorem word_in_seed (W : List ℤ) (i : ℕ) (hi : i < W.length) :
    some (word W i) = W[i]? := by
  have stable (m : ℕ) : (S W m)[i]? = W[i]? := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (S W m ++ [_])[i]? = _
      rw [List.getElem?_append_left (by rw [S_length]; omega), ih]
  exact (List.getElem?_eq_getElem (by rw [S_length]; omega : i < (S W (i+1)).length)).symm.trans
    (stable (i+1))

/-- A repeated suffix cannot copy a first occurrence one period backwards. -/
theorem span_of_fresh_tail {W X Y : List ℤ} {d b t : ℕ}
    (fresh : FreshTail W d) (hY : Y ≠ [])
    (hw : S W t = X ++ (List.replicate (b+1) Y).flatten) :
    b * Y.length ≤ t+d := by
  obtain ⟨hpos,hfit,hper⟩ := orbit_power_of_suffix hY hw (by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hfit hper
  obtain ⟨hd, hf⟩ := fresh
  by_contra! large
  let n := W.length-1
  have hn : n+1 = W.length := by dsimp [n]; omega
  obtain ⟨a,ha,ne⟩ := hf (n-Y.length) (by omega) (by omega)
  have h := hper (n-a) (by omega) (by omega)
  change W[n-Y.length-a]? ≠ W[n-a]? at ne
  apply ne
  rw [← word_in_seed W _ (by omega), ← word_in_seed W _ (by omega)]
  congr 1
  rw [show n-Y.length-a = n-a-Y.length by omega]
  exact h.symm

private theorem k_suffix_of_fits {A T : List ℤ} (hT : T ≠ [])
    (fits : ∀ X Y : List ℤ, Y ≠ [] →
      A ++ T = X ++ (List.replicate (k (A ++ T)) Y).flatten →
      2 ≤ k (A ++ T) → k (A ++ T)*Y.length ≤ T.length) :
    k (A ++ T) = k T := by
  apply le_antisymm
  · by_cases h : 2 ≤ k (A ++ T)
    · obtain ⟨X,Y,hY,he⟩ := k_attained (by simp [hT] : A ++ T ≠ [])
      have hf := fits X Y hY he h
      have hl := congrArg List.length he
      simp at hl
      have ha : A.length ≤ X.length := by omega
      have hd := congrArg (List.drop A.length) he
      simp [List.drop_append,Nat.sub_eq_zero_of_le ha] at hd
      exact le_csSup (bddAbove_exponents _) ⟨_,Y,hY,hd⟩
    · have := one_le_k hT; omega
  · obtain ⟨X,Y,hY,he⟩ := k_attained hT
    exact le_csSup (bddAbove_exponents _) ⟨A++X,Y,hY,
      (congrArg (A ++ ·) he).trans (List.append_assoc ..).symm⟩

/-- If the last d+1 letters are new, retaining a suffix of length at least
t+2d gives the same curling numbers through delay t. -/
theorem truncate_at_fresh_tail {A T : List ℤ} {d t : ℕ}
    (fresh : FreshTail (A++T) d) (hT : T ≠ []) (horizon : t+2*d ≤ T.length) :
    S (A++T) t = A ++ S T t ∧ k (S (A++T) t) = k (S T t) := by
  have step (j : ℕ) (hj : j+2*d ≤ T.length)
      (he : S (A++T) j = A ++ S T j) : k (S (A++T) j) = k (S T j) := by
    rw [he]
    apply k_suffix_of_fits (S_ne_nil hT j)
    intro X Y hY hw hk
    rw [← he] at hw hk ⊢
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show k (S (A++T) j) ≠ 0 by omega)
    rw [hb] at hw ⊢
    have hspan := span_of_fresh_tail fresh hY hw
    have hy := Nat.mul_le_mul_right Y.length (show 1 ≤ b by omega)
    rw [Nat.one_mul] at hy
    rw [Nat.succ_mul,S_length]
    omega
  induction t with
  | zero => exact ⟨rfl,step 0 horizon rfl⟩
  | succ t ih =>
    obtain ⟨he,hk⟩ := ih (by omega)
    have hn : S (A++T) (t+1) = A ++ S T (t+1) := by
      change S (A++T) t ++ [_] = A ++ (S T t ++ [_])
      rw [← hk,he,List.append_assoc]
    exact ⟨hn,step _ horizon hn⟩

end CurlingFreshSuffix
