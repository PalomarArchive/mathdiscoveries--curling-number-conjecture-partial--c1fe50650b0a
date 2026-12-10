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
public import CurlingNumberPartial.R64.M030
public import CurlingNumberPartial.R64.M031
public import CurlingNumberPartial.R64.M032
public import CurlingNumberPartial.R64.M034
public import CurlingNumberPartial.R64.M036
public import CurlingNumberPartial.R64.M041
public import CurlingNumberPartial.R64.M065

@[expose] public section

namespace CurlingPartialR64.M081
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.FreshPower

open CurlingPartialR64.M019.CurlingFreshSuffix
open CurlingPartialR64.M022.CurlingNumberPartial.FastCurl
open CurlingPartialR64.M065.CurlingNumberPartial.SuffixLength
/-- Survivors retain the longer of the known suffix and the proposed power.
The suffix of length p determines the root even when the power starts earlier. -/
def possible : ℕ → ℕ → List ℤ → Bool
  | 0, _, _ => true
  | fuel+1, age, H =>
    let lower := kR H.reverse
    (List.range age).any fun d =>
      let p := d+1
      let U := H.drop (H.length-p)
      ((List.range (age/p)).any fun b =>
        let e := b+2
        let V := (List.replicate e U).flatten
        decide (lower ≤ e) &&
          (if H.length ≤ V.length then
            decide (H <:+ V) && possible fuel (age+1) (V ++ [Int.ofNat e])
          else
            decide (V <:+ H) && possible fuel (age+1) (H ++ [Int.ofNat e])))

/-- Every orbit avoiding one survives the suffix-power test for the indicated
number of steps. The unknown left context may contain arbitrary integers. -/
theorem possible_of_avoids {W H : List ℤ} {d t fuel : ℕ}
    (fresh : FreshTail W d) (hs : H <:+ S W t) (len : d+t < H.length)
    (avoids : ∀ i < fuel, 2 ≤ k (S W (t+i))) : possible fuel (d+t) H = true := by
  induction fuel generalizing t H with
  | zero => rfl
  | succ fuel ih =>
    let e := k (S W t)
    have two : 2 ≤ e := by simpa [e] using avoids 0 (by omega)
    have stateNe : S W t ≠ [] := by
      intro eq
      have upper := k_le_length (S W t)
      change 2 ≤ k (S W t) at two
      rw [eq] at upper two
      simp at upper
      omega
    obtain ⟨X,U,ne,power⟩ := k_attained stateNe
    change S W t = X ++ (List.replicate e U).flatten at power
    let p := U.length
    have pos : 0 < p := List.length_pos_iff.mpr ne
    have ee : e = (e-2)+2 := by omega
    have span := span_of_fresh_tail (b := e-1) fresh ne
      (show S W t = X ++ (List.replicate (e-1+1) U).flatten by
        rwa [show e-1+1=e by omega])
    have bound : (e-1)*p ≤ d+t := by simpa [p,Nat.add_comm] using span
    have boundp : p ≤ d+t := le_trans (Nat.le_mul_of_pos_left p (by omega)) bound
    have epos := (Nat.le_div_iff_mul_le pos).2 bound
    have vs : (List.replicate e U).flatten <:+ S W t := ⟨X,power.symm⟩
    have us : U <:+ S W t := by
      apply List.IsSuffix.trans _ vs
      rw [show e = (e-1)+1 by omega,List.replicate_succ',List.flatten_append]
      simp
    have usH := List.suffix_of_suffix_length_le us hs (show U.length ≤ H.length by omega)
    have root : H.drop (H.length-p) = U := suffix_eq_of_length_eq
      (List.drop_suffix _ H) usH (by simp only [List.length_drop]; change _ = p; omega)
    have lower : kR H.reverse ≤ e := by
      rw [kR_eq,List.reverse_reverse]
      obtain ⟨A,hA⟩ := hs
      change k H ≤ k (S W t)
      rw [← hA]
      exact CurlingPartialR64.M034.CurlingNumberPartial.GlueReplay.suffix_k_le A H
    rw [possible,List.any_eq_true]
    refine ⟨p-1,List.mem_range.mpr (by omega),?_⟩
    simp only [show p-1+1=p by omega,root,List.any_eq_true]
    refine ⟨e-2,List.mem_range.mpr (by omega),?_⟩
    simp only [← ee,decide_eq_true lower,Bool.true_and]
    have step {V : List ℤ} (sub : V <:+ S W t) (le : H.length ≤ V.length) :
        possible fuel (d+t+1) (V ++ [Int.ofNat e]) = true := by
      have hs' : V ++ [Int.ofNat e] <:+ S W (t+1) := by
        obtain ⟨A,ha⟩ := sub
        exact ⟨A,by change A ++ (V ++ _) = S W t ++ _; exact (List.append_assoc ..).symm.trans (congrArg (· ++ [Int.ofNat e]) ha)⟩
      rw [Nat.add_assoc]
      apply ih hs' (by simp; omega)
      intro i hi
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using avoids (i+1) (by omega)
    split
    next h =>
      simp only [decide_eq_true (List.suffix_of_suffix_length_le hs vs h),Bool.true_and]
      exact step vs h
    next h =>
      simp only [decide_eq_true (List.suffix_of_suffix_length_le vs hs (by omega)),Bool.true_and]
      exact step hs le_rfl

/-- At a fresh suffix, a failed power test gives a hitting time less than
the test depth for every integer left context. -/
theorem hit_of_failed_power_test {W H : List ℤ} {d fuel : ℕ}
    (fresh : FreshTail W d) (hs : H <:+ W) (len : d < H.length)
    (test : possible fuel d H = false) : ∃ i < fuel, k (S W i) = 1 := by
  by_contra! never
  have hn : W ≠ [] := by intro nil; have := fresh.1; simp_all
  have pass := possible_of_avoids (t := 0) fresh hs len (fuel := fuel) (by
    intro i hi
    have := one_le_k (S_ne_nil hn i)
    have := never i hi
    simpa only [Nat.zero_add] using (show 2 ≤ k (S W i) by omega))
  simp [test] at pass

set_option maxRecDepth 20000 in
theorem first_232223_test : possible 7 5 [2,3,2,2,2,3] = false := by decide +kernel

end CurlingNumberPartial.FreshPower
