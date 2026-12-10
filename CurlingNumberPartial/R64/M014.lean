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

@[expose] public section

namespace CurlingPartialR64.M014
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.RecordFuture

open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- The letter marking a cube record and its preceding 3B letters cannot
be copied backward by a future suffix power. Such a copy would carry an
earlier short cube back to the record itself. -/
theorem future_period_span {α : Type*} {x : ℕ → α} {seed n p B q b t : ℕ}
    (hs : seed ≤ B) (hp : B < p) (ht : 0 < t)
    (minimal : ∀ r, IsPow x n r 3 → p ≤ r)
    (prior : ∀ i, seed ≤ i → i < n → x i = x n → ∃ r ≤ B, IsPow x i r 3)
    (future : IsPow x (n+t) q (b+1)) : b*q < t+3*B := by
  by_contra! large
  obtain ⟨hq, hlen, fold⟩ := future
  simp only [Nat.add_mul,Nat.one_mul] at hlen fold
  have shift (i : ℕ) (hi : i ≤ n) (hnear : n ≤ i+3*B) : x i = x (i-q) :=
    fold i (by omega) (by omega)
  obtain ⟨r,hr,hc⟩ := prior (n-q) (by omega) (by omega) (shift n le_rfl (by omega)).symm
  have small : IsPow x n r 3 := by
    refine ⟨hc.1,by have := hc.2.1; omega,fun i hi hlow => ?_⟩
    have base := hc.2.2 (i-q) (by have := hc.2.1; omega) (by have := hc.2.1; omega)
    rw [shift i hi.le (by omega),shift (i-r) (by omega) (by omega),
      base,Nat.sub_sub,Nat.sub_sub,Nat.add_comm q r]
  have := minimal r small
  omega

/-- Every future suffix power after a three record has a bounded span
beyond its first copy, at all positive delays t. -/
theorem record_future_suffix_bound {L X Y : List ℤ} {m p B b t : ℕ}
    (hL : L ≠ []) (hs : L.length ≤ B) (hp : B < p) (ht : 0 < t)
    (now : k (S L m) = 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (hY : Y ≠ []) (hw : S L (m+t) = X ++ (List.replicate (b+1) Y).flatten) :
    b*Y.length < t+3*B := by
  apply future_period_span (x := word L) hs hp ht minimal
  · intro i hi him eqletter
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have hk : k (S L j) = 3 := by
      simpa only [word_generated,now,Int.ofNat.injEq] using eqletter
    obtain ⟨A,U,hU,hu⟩ := k_attained (S_ne_nil hL j)
    rw [hk] at hu
    exact earlier j (by omega) ⟨_,orbit_power_of_suffix hU hu (by decide)⟩
  · simpa only [Nat.add_assoc] using orbit_power_of_suffix hY hw (by omega)

private theorem prefix_discard {A T : List ℤ} (hT : T ≠ [])
    (fits : 2 ≤ k (A++T) → ∃ X Y : List ℤ, Y ≠ [] ∧
      A++T = X ++ (List.replicate (k (A++T)) Y).flatten ∧
      k (A++T)*Y.length ≤ T.length) : k (A++T) = k T := by
  apply le_antisymm
  · by_cases h : 2 ≤ k (A++T)
    · obtain ⟨X,Y,hY,he,hfit⟩ := fits h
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

/-- Through each delay t satisfying t+6B ≤ 3p+2, a first large cube
and its three root copies by themselves give identical outputs. -/
theorem record_agrees_with_bare_cube {L A Y : List ℤ} {m p B t : ℕ}
    (hL : L ≠ []) (hs : L.length ≤ B) (hp : B < p)
    (now : k (S L m) = 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (hlen : Y.length = p) (hw : S L m = A ++ (List.replicate 3 Y).flatten)
    (horizon : t+6*B ≤ 3*p+2) :
    let C := (List.replicate 3 Y).flatten
    S L (m+t) = A ++ S C t ∧ k (S L (m+t)) = k (S C t) := by
  let C := (List.replicate 3 Y).flatten
  have lenC : C.length = 3*p := by simp [C,hlen]; omega
  have neC : C ≠ [] := List.length_pos_iff.mp (by omega)
  change S L (m+t) = A ++ S C t ∧ _
  induction t with
  | zero =>
    change S L m = A++C ∧ k (S L m) = k C
    refine ⟨hw,?_⟩
    rw [hw]
    apply prefix_discard neC
    intro _
    have kA : k (A++C) = 3 := hw ▸ now
    rw [kA]
    exact ⟨A,Y,List.length_pos_iff.mp (by omega),rfl,by omega⟩
  | succ t ih =>
    obtain ⟨eqW,eqk⟩ := ih (by omega)
    have next : S L (m+(t+1)) = A ++ S C (t+1) := by
      change S L (m+t) ++ [_] = A ++ (S C t ++ [_])
      rw [eqW,← eqk,List.append_assoc]
      rfl
    refine ⟨next,?_⟩
    rw [next]
    apply prefix_discard (S_ne_nil neC _)
    intro hh
    rw [← next] at hh ⊢
    obtain ⟨X,U,hU,he⟩ := k_attained (S_ne_nil hL (m+(t+1)))
    refine ⟨X,U,hU,he,?_⟩
    let b := k (S L (m+(t+1)))-1
    have hb : 1 ≤ b := by dsimp [b]; omega
    have ee : k (S L (m+(t+1))) = b+1 := by dsimp [b]; omega
    rw [ee] at he ⊢
    have hspan := record_future_suffix_bound hL hs hp (by omega : 0 < t+1)
      now minimal earlier hU he
    have hu := Nat.mul_le_mul_right U.length hb
    rw [Nat.one_mul] at hu
    rw [Nat.add_mul,Nat.one_mul,S_length,lenC]
    omega

end CurlingNumberPartial.RecordFuture
