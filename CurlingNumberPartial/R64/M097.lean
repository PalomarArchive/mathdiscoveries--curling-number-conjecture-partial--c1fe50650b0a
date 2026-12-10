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
public import CurlingNumberPartial.R64.M081
public import CurlingNumberPartial.R64.M083
public import CurlingNumberPartial.R64.M085

@[expose] public section

namespace CurlingPartialR64.M097
open _root_.CurlingNumberPartial
namespace CoveredAlphabet
open CurlingNumberPartial
open CurlingPartialR64.M030.CurlingNumberPartial (floorSeq_length)
open CurlingPartialR64.M032.CurlingNumberPartial.FloorRun (late_high_run_output_eq)
/-- The five outputs starting at a late two are binary as long as none is one. -/
theorem five_after_two {L : List ℤ} {a j : ℕ} (late : L.length ≤ a+1)
    (two : k (S L a) = 2) (fit : j < 5)
    (low : ∀ i ≤ j, 2 ≤ k (S L (a+i))) : k (S L (a+j)) ≤ 3 := by
  classical
  have ex : ∃ d, d ≤ j ∧ k (S L (a+(j-d))) = 2 := ⟨j,by simp [two]⟩
  let d := Nat.find ex
  obtain ⟨le,last⟩ := Nat.find_spec ex
  change d ≤ j at le
  change k (S L (a+(j-d))) = 2 at last
  by_cases zero : d = 0
  · simpa [zero] using last.le.trans (by decide : 2 ≤ 3)
  have high (u : ℕ) (hu : u ≤ d-1) : 3 ≤ k (S L (a+(j-d)+1+u)) := by
    let v := j-d+1+u
    have hv : v ≤ j := by dsimp [v]; omega
    have bound := low v hv
    have ne : k (S L (a+v)) ≠ 2 := by
      intro eq
      apply Nat.find_min ex (m := j-v) (by change j-v < d; dsimp [v]; omega)
      exact ⟨by omega,by rwa [show j-(j-v)=v by omega]⟩
    rw [show a+(j-d)+1+u=a+v by dsimp [v]; omega]
    omega
  have val := late_high_run_output_eq (g := d-1) (by omega : L.length ≤ a+(j-d)+1) last high
  rw [show a+(j-d)+1+(d-1)=a+j by omega] at val
  have size := k_le_length (CurlingPartialR64.M030.CurlingNumberPartial.floorSeq 3 (d-1))
  rw [floorSeq_length] at size
  rw [val]
  apply max_le (by decide)
  change k (CurlingPartialR64.M030.CurlingNumberPartial.floorSeq 3 (d-1)) ≤ 3
  omega

/-- Once the last p letters belong to an alphabet, terminal squares of
period at most p preserve membership in that alphabet at every later cut. -/
theorem propagate {Y : List ℤ} {s p : ℕ} {A : ℤ → Prop}
    (start : ∀ j < p, ∀ x, Y[s+j]? = some x → A x)
    (cover : ∀ i, s+p ≤ i → i < Y.length → ∃ Q : List ℤ, Q ≠ [] ∧
      Q.length ≤ p ∧ Q ++ Q <:+ Y.take (i+1)) :
    ∀ j, s+j < Y.length → ∀ x, Y[s+j]? = some x → A x := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro fit x atX
    by_cases early : j < p
    · exact start j early x atX
    obtain ⟨Q,ne,bound,H,sq⟩ := cover (s+j) (by omega) fit
    have size := congrArg List.length sq
    simp only [List.length_append,List.length_take,Nat.min_eq_left fit] at size
    have pos := List.length_pos_iff.mpr ne
    have copy (i : ℕ) (hi : i < Q.length) :
        Y[H.length+i]? = Y[H.length+Q.length+i]? := by
      have h1 : H.length+i < s+j+1 := by omega
      have h2 : H.length+Q.length+i < s+j+1 := by omega
      rw [← List.getElem?_take_of_lt h1,← List.getElem?_take_of_lt h2,← sq]
      simp only [List.getElem?_append_right (by omega : H.length ≤ H.length+i),
        List.getElem?_append_right (by omega : H.length ≤ H.length+Q.length+i),
        Nat.add_sub_cancel_left, show H.length+Q.length+i-H.length=Q.length+i by omega,
        List.getElem?_append_left hi,List.getElem?_append_right (by omega : Q.length ≤ Q.length+i)]
    have eq := copy (Q.length-1) (by omega)
    rw [show H.length+(Q.length-1)=s+(j-Q.length) by omega,
      show H.length+Q.length+(Q.length-1)=s+j by omega] at eq
    exact ih (j-Q.length) (by omega) (by omega) x (eq.trans atX)

end CoveredAlphabet
