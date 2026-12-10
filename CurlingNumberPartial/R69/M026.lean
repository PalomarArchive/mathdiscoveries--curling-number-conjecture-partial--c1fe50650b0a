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

@[expose] public section

namespace CurlingPartialR69.M026
open _root_.CurlingNumberPartial
open CurlingNumberPartial
open CurlingPartialR69.M017.CurlingNumberPartial
open CurlingPartialR69.M021.SuffixPower
namespace CurlingCertificate

/-- Input v lists the most recent letter first. -/
def hasPower (v : List ℤ) (r : ℕ) : Bool :=
  (List.range (v.length / r)).any fun i =>
    let Y := v.take (i+1)
    ((List.replicate r Y).flatten).isPrefixOf v

theorem hasPower_iff (v : List ℤ) {r : ℕ} (hr : 0 < r) :
    hasPower v r = true ↔ r ≤ k v.reverse := by
  simp only [hasPower, List.any_eq_true, List.mem_range, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i, hi, hp⟩
    have hv : i+1 ≤ v.length :=
      (show i+1 ≤ v.length / r by omega).trans (Nat.div_le_self _ _)
    have hY : (v.take (i+1)).reverse ≠ [] := by
      intro he
      have := congrArg List.length he
      simp [List.length_take, Nat.min_eq_left hv] at this
    apply le_k_of_suffix_power hY
    rw [← reverse_flatten_replicate']
    exact List.reverse_suffix.mpr hp
  · intro hk
    have hv : v.reverse ≠ [] := by
      intro h
      have hl := k_le_length v.reverse
      rw [h] at hl hk
      simp only [List.length_nil] at hl
      omega
    obtain ⟨Y, hy, hs⟩ := suffix_power_of_le_k hv hk
    have hp := List.reverse_prefix.mpr hs
    rw [List.reverse_reverse, reverse_flatten_replicate'] at hp
    have hlen := hp.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, List.length_reverse] at hlen
    have hq : Y.length ≤ v.length/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hlen)
    have hpos := List.length_pos_iff.mpr hy
    refine ⟨Y.length-1, by omega, ?_⟩
    rw [show Y.length-1+1=Y.length by omega]
    obtain ⟨T, heq⟩ := hp
    have htake : v.take Y.length = Y.reverse := by
      rw [← heq, show r = (r-1)+1 by omega, List.replicate_succ, List.flatten_cons,
        List.append_assoc, ← (List.length_reverse : Y.reverse.length = Y.length), List.take_left]
    rw [htake]
    exact ⟨T,heq⟩

def traceOK (a : ℕ) (v : List ℤ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (a ≤ x) && !(hasPower v (x+1)) &&
      (decide (x = a) || hasPower v x) && traceOK a ((x : ℤ) :: v) xs

/-- A successful check certifies every transition, including ties at the floor. -/
theorem trace_step {a x : ℕ} {v : List ℤ} {xs : List ℕ} (ha : 0 < a)
    (h : traceOK a v (x::xs) = true) :
    max a (k v.reverse) = x ∧ traceOK a ((x : ℤ)::v) xs = true := by
  simp only [traceOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨hax, hn⟩, hx⟩, hrest⟩ := h
  have hup : k v.reverse < x+1 := by
    by_contra! h'
    have := (hasPower_iff v (by omega : 0 < x+1)).mpr h'
    simp_all
  refine ⟨?_, hrest⟩
  rcases hx with hx | hx
  · omega
  · have := (hasPower_iff v (by omega : 0 < x)).mp hx
    omega

/-- A checked trace from an arbitrary prefix equals the corresponding part
of any word sequence satisfying the promoted recurrence. -/
theorem trace_end {a : ℕ} (ha : 0 < a) (f : ℕ → List ℤ)
    (step : ∀ j, f (j+1) = f j ++ [((max a (k (f j)) : ℕ) : ℤ)])
    (xs : List ℕ) (j : ℕ) (v : List ℤ) (start : f j = v.reverse)
    (ok : traceOK a v xs = true) :
    f (j+xs.length) = v.reverse ++ xs.map (fun x => (x : ℤ)) := by
  induction xs generalizing j v with
  | nil => simpa using start
  | cons x xs ih =>
    obtain ⟨he,hok⟩ := trace_step ha ok
    have hj : f (j+1) = ((x : ℤ)::v).reverse := by
      rw [step, start, he, List.reverse_cons]
    have hh := ih (j+1) ((x : ℤ)::v) hj hok
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hh

def bits : List ℤ → ℕ
  | [] => 0
  | x :: xs => x.toNat % 2 + 2 * bits xs

private theorem bits_append (V T : List ℤ) :
    bits (V ++ T) = bits V + 2^V.length * bits T := by
  induction V with
  | nil => simp [bits]
  | cons x xs ih => simp [bits, ih, pow_succ]; ring

private theorem bits_lt (V : List ℤ) : bits V < 2^V.length := by
  induction V with
  | nil => decide
  | cons x xs ih =>
    simp [bits, pow_succ]
    have := Nat.mod_lt x.toNat (by decide : 0 < 2)
    omega

private theorem bits_prefix (V T : List ℤ) (h : V <+: T) :
    bits T % 2^V.length = bits V := by
  obtain ⟨U,rfl⟩ := h
  rw [bits_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bits_lt V)]

private theorem bits_drop (V T : List ℤ) :
    bits (V ++ T) / 2^V.length = bits T := by
  rw [bits_append, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (bits_lt V), Nat.zero_add]

/-- Equal overlapping copies have the same binary residues under any
binary encoding of their letters. The list comparison handles collisions. -/
private theorem bits_power (V Y : List ℤ) {s : ℕ}
    (hp : (List.replicate (s+1) Y).flatten <+: V) :
    bits V % 2^(s*Y.length) = (bits V / 2^Y.length) % 2^(s*Y.length) := by
  let T := (List.replicate s Y).flatten
  have hlen : T.length = s*Y.length := by simp [T]
  obtain ⟨R, he⟩ := hp
  have hv : V = Y ++ (T ++ R) := by simpa [T, List.replicate_succ, List.append_assoc] using he.symm
  have ht : T <+: V := by
    refine ⟨Y ++ R, ?_⟩
    simpa [T, List.replicate_succ', List.append_assoc] using he
  calc
    _ = bits T := by rw [← hlen]; exact bits_prefix T V ht
    _ = _ := by rw [hv, bits_drop, ← hlen]; exact (bits_prefix T (T++R) ⟨R,rfl⟩).symm

def fastPower (v : List ℤ) (n b r : ℕ) : Bool :=
  (List.range (n/r)).any fun i =>
    let q := i+1
    let m := 2^((r-1)*q)
    decide (b % m = (b / 2^q) % m) &&
      ((List.replicate r (v.take q)).flatten).isPrefixOf v

private theorem fastPower_eq (v : List ℤ) {r : ℕ} (hr : 0 < r) :
    fastPower v v.length (bits v) r = hasPower v r := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastPower, hasPower, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i,hi,_,hp⟩
    exact ⟨i,hi,hp⟩
  · rintro ⟨i,hi,hp⟩
    refine ⟨i,hi,?_,hp⟩
    have hq : i+1 ≤ v.length := (show i+1 ≤ v.length/r by omega).trans (Nat.div_le_self _ _)
    have hs : r-1+1 = r := by omega
    have he := bits_power v (v.take (i+1)) (s := r-1) (hs.symm ▸ hp)
    simpa [List.length_take, Nat.min_eq_left hq] using he

def fastTrace (a : ℕ) (v : List ℤ) (n b : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (a ≤ x) && !(fastPower v n b (x+1)) &&
      (decide (x = a) || fastPower v n b x) &&
      fastTrace a ((x : ℤ)::v) (n+1) (x%2+2*b) xs

private theorem fastTrace_sound (a : ℕ) (ha : 0 < a) (xs : List ℕ) (v : List ℤ)
    (h : fastTrace a v v.length (bits v) xs = true) : traceOK a v xs = true := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [fastTrace, Bool.and_eq_true, decide_eq_true_eq] at h
    have hx := h.1.1.1
    rw [fastPower_eq v (by omega : 0 < x+1), fastPower_eq v (by omega : 0 < x)] at h
    simp only [traceOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, ih _ (by simpa [bits] using h.2)⟩

def fourCopies (b : List ℕ) : List ℕ := b ++ b ++ b ++ b ++ [4]
def letters : List ℕ := fourCopies (fourCopies (fourCopies [3,3,3,3,4])) ++ [4]

set_option maxRecDepth 10000 in
/-- The promoted recurrence with floor three exceeds four at length 342. -/
theorem floor_three_exceeds_four (f : ℕ → List ℤ) (init : f 0 = [])
    (step : ∀ j, f (j+1) = f j ++ [((max 3 (k (f j)) : ℕ) : ℤ)]) :
    4 < k (f 342) := by
  have hcheck : traceOK 3 [] letters = true :=
    fastTrace_sound 3 (by decide) letters [] (by decide +kernel)
  have he := trace_end (by decide : 0 < 3) f step letters 0 [] init hcheck
  have hlen : letters.length = 342 := by decide
  rw [hlen] at he
  simp only [Nat.zero_add, List.reverse_nil, List.nil_append] at he
  rw [he]
  have hpow : hasPower (letters.map (fun x => (x : ℤ))).reverse 5 = true := by decide +kernel
  have hend := (hasPower_iff _ (by decide : 0 < 5)).mp hpow
  rw [List.reverse_reverse] at hend
  omega

def threeCopies (b : List ℕ) : List ℕ := b ++ b ++ b ++ [3]
def binaryLetters : List ℕ := threeCopies (threeCopies [2,2,2,3]) ++ [3]

/-- The promoted recurrence with floor two exceeds three at length 41. -/
theorem floor_two_exceeds_three (f : ℕ → List ℤ) (init : f 0 = [])
    (step : ∀ j, f (j+1) = f j ++ [((max 2 (k (f j)) : ℕ) : ℤ)]) :
    3 < k (f 41) := by
  have hcheck : traceOK 2 [] binaryLetters = true :=
    fastTrace_sound 2 (by decide) binaryLetters [] (by decide +kernel)
  have he := trace_end (by decide : 0 < 2) f step binaryLetters 0 [] init hcheck
  have hlen : binaryLetters.length = 41 := by decide
  rw [hlen] at he
  simp only [Nat.zero_add, List.reverse_nil, List.nil_append] at he
  rw [he]
  have hpow : hasPower (binaryLetters.map (fun x => (x : ℤ))).reverse 4 = true := by decide +kernel
  have hend := (hasPower_iff _ (by decide : 0 < 4)).mp hpow
  rw [List.reverse_reverse] at hend
  omega

end CurlingCertificate

open CurlingPartialR69.M023.CurlingExcursion
open CurlingPartialR69.M025.CurlingPowerBound
open CurlingCertificate
namespace CurlingCritical

end CurlingCritical
