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

@[expose] public section

namespace CurlingPartialR64.M022
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.FastCurl

open CurlingNumberPartial
/-- `R` starts with `r` copies of its (nonempty) first `p` letters. -/
def isRepR (R : List ℤ) (p r : ℕ) : Bool :=
  !(R.take p).isEmpty && ((List.replicate r (R.take p)).flatten).isPrefixOf R

/-- Certificate that `k R.reverse = c`, witnessed by period `p`. -/
def certOK (R : List ℤ) (c p : ℕ) : Bool :=
  decide (1 ≤ c) && isRepR R p c &&
    (List.range (R.length / (c + 1) + 1)).all fun q => !isRepR R q (c + 1)

/-- Longest common prefix length. -/
def lcp : List ℤ → List ℤ → ℕ
  | a :: as, b :: bs => if a = b then lcp as bs + 1 else 0
  | _, _ => 0

/-- Scan periods `q + 1 = 1, 2, …`, keeping the best repetition count. -/
def bestAux (R : List ℤ) : List ℤ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, c, p => (c, p)
  | _ :: t, q, c, p =>
    if c < (lcp R t + (q + 1)) / (q + 1) then
      bestAux R t (q + 1) ((lcp R t + (q + 1)) / (q + 1)) (q + 1)
    else bestAux R t (q + 1) c p

/-- Fast curling number of the reversed word. -/
def kR (R : List ℤ) : ℕ :=
  match bestAux R R 0 0 0 with
  | (c, p) =>
    if certOK R c p then c
    else CurlingPartialR64.M017.CurlingNumberPartial.Computable.kc
      R.reverse

theorem reverse_flatten_replicate (Z : List ℤ) (r : ℕ) :
    ((List.replicate r Z).flatten).reverse = (List.replicate r Z.reverse).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
      List.replicate_succ', List.flatten_append]
    simp

/-- Soundness: a passing `isRepR` gives a literal suffix power of the forward word. -/
theorem witness_of_isRepR {R : List ℤ} {p r : ℕ} (h : isRepR R p r = true) :
    ∃ X Y : List ℤ, Y ≠ [] ∧ R.reverse = X ++ (List.replicate r Y).flatten := by
  simp only [isRepR, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    at h
  obtain ⟨hne, hpre⟩ := h
  rw [List.isPrefixOf_iff_prefix] at hpre
  obtain ⟨D, hD⟩ := hpre
  refine ⟨D.reverse, (R.take p).reverse, by simpa using hne, ?_⟩
  have hR : R.reverse = ((List.replicate r (R.take p)).flatten ++ D).reverse := by
    rw [hD]
  rw [hR, List.reverse_append, reverse_flatten_replicate]

/-- Completeness: a literal suffix power of the forward word passes `isRepR`. -/
theorem isRepR_of_witness {L X Y : List ℤ} {r : ℕ} (hY : Y ≠ []) (hr : 1 ≤ r)
    (hL : L = X ++ (List.replicate r Y).flatten) :
    isRepR L.reverse Y.length r = true := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hR : L.reverse =
      Y.reverse ++ ((List.replicate s Y.reverse).flatten ++ X.reverse) := by
    rw [hL, List.reverse_append, reverse_flatten_replicate, List.replicate_succ,
      List.flatten_cons, List.append_assoc]
  have htake : L.reverse.take Y.length = Y.reverse := by
    rw [hR]
    simp
  simp only [isRepR, htake, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  refine ⟨by simpa using hY, ?_⟩
  rw [List.isPrefixOf_iff_prefix]
  refine ⟨X.reverse, ?_⟩
  rw [hR, List.replicate_succ, List.flatten_cons, List.append_assoc]

/-- A passing certificate pins the curling number. -/
theorem k_eq_of_certOK {L : List ℤ} {c p : ℕ} (h : certOK L.reverse c p = true) :
    k L = c := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨hc, hrep⟩, hnone⟩ := h
  obtain ⟨X, Y, hY, hXY⟩ := witness_of_isRepR hrep
  rw [List.reverse_reverse] at hXY
  have hge : c ≤ k L := le_csSup (bddAbove_exponents L) ⟨X, Y, hY, hXY⟩
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  have hLne : L ≠ [] := by
    rintro rfl
    have := k_le_length ([] : List ℤ)
    simp at this
    omega
  obtain ⟨X', Y', hY', hL'⟩ := k_attained hLne
  have hsplit : L = (X' ++ (List.replicate (k L - (c + 1)) Y').flatten) ++
      (List.replicate (c + 1) Y').flatten := by
    rw [List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      Nat.sub_add_cancel (by omega)]
    exact hL'
  have hrep' := isRepR_of_witness hY' (by omega) hsplit
  have hlen : (c + 1) * Y'.length ≤ L.length := by
    have := congrArg List.length hsplit
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at this
    rw [this]
    omega
  have hq : Y'.length < L.reverse.length / (c + 1) + 1 := by
    rw [List.length_reverse]
    have h1 := Nat.div_le_div_right (c := c + 1) hlen
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < c + 1)] at h1
    omega
  have := hnone Y'.length hq
  rw [hrep'] at this
  exact absurd this (by decide)

theorem kR_eq (R : List ℤ) : kR R = k R.reverse := by
  unfold kR
  split
  rename_i c p _
  split
  · rename_i hc
    rw [← List.reverse_reverse R] at hc
    exact (k_eq_of_certOK hc).symm
  · exact (CurlingPartialR64.M017.CurlingNumberPartial.Computable.k_eq_kc
      R.reverse).symm

/-- Run the orbit on a reversed word for at most `fuel` steps. -/
def reachR (R : List ℤ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    match kR R with
    | 1 => true
    | c => reachR (Int.ofNat c :: R) fuel

theorem S_succ_reverse (L : List ℤ) (n : ℕ) :
    (S L (n + 1)).reverse = Int.ofNat (k (S L n)) :: (S L n).reverse := by
  simp [S]

theorem exists_one_of_reachR (L : List ℤ) (fuel : ℕ) :
    ∀ n, reachR (S L n).reverse fuel = true → ∃ m, k (S L m) = 1 := by
  induction fuel with
  | zero => intro n h; simp [reachR] at h
  | succ f ih =>
    intro n h
    have hk := kR_eq (S L n).reverse
    rw [List.reverse_reverse] at hk
    by_cases h1 : k (S L n) = 1
    · exact ⟨n, h1⟩
    · have hstep : reachR (S L n).reverse (f + 1) =
          reachR (Int.ofNat (k (S L n)) :: (S L n).reverse) f := by
        simp only [reachR]
        rw [hk]
        split
        · rename_i heq; exact absurd heq h1
        · rfl
      rw [hstep, ← S_succ_reverse] at h
      exact ih (n + 1) h

end CurlingNumberPartial.FastCurl
