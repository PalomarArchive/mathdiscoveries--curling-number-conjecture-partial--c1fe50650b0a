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
public import CurlingNumberPartial.R64.M097
public import CurlingNumberPartial.R64.M098

@[expose] public section

namespace CurlingPartialR64.M103
open _root_.CurlingNumberPartial
namespace RecurrentCover
open CurlingNumberPartial
open CurlingPartialR64.M036.CurlingRecurrence
open CurlingMissingTransition CurlingRecurrentFactors
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
open CurlingPartialR64.M022.CurlingNumberPartial.FastCurl
open CurlingPartialR64.M085.OrbitPrefix (stage_getElem_eq_word)
open CurlingPartialR64.M034.CurlingNumberPartial.GlueReplay (suffix_k_le)
private theorem suffix_at {L R : List ℤ} {t : ℕ}
    (h : Ends (word L) R (L.length+t)) : R.reverse <:+ S L t := by
  let W := S L t
  have sz : W.length=L.length+t := S_length ..
  have fit := h.1
  have eq : W.drop (W.length-R.length) = R.reverse := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      have lim : i < R.length := by simpa using hj
      have read := h.2 (R.length-1-i) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at read
      simp only [List.getElem_drop,List.getElem_reverse]
      rw [stage_getElem_eq_word]
      convert Option.some.inj read using 2
      omega
  exact eq ▸ List.drop_suffix _ W

private theorem extension {L R : List ℤ} {N : ℕ}
    (bin : ∀ t ≥ N, k (S L t)=2 ∨ k (S L t)=3) (often : OftenEnds L R) :
    OftenEnds L (2::R) ∨ OftenEnds L (3::R) := by
  by_cases two : OftenEnds L (2::R)
  · exact Or.inl two
  right
  unfold OftenEnds at two
  push Not at two
  obtain ⟨B,blocked⟩ := two
  intro M
  obtain ⟨n,late,seen⟩ := often (L.length+N+B+M)
  let t := n-L.length
  have eq : n=L.length+t := by dsimp [t]; omega
  have letter : word L n = (k (S L t) : ℤ) := by rw [eq,word_generated]; rfl
  have more := ends_cons seen
  rcases bin t (by dsimp [t]; omega) with low|high
  · rw [letter,low] at more
    exact (blocked (n+1) (by omega) more).elim
  · exact ⟨n+1,by omega,by simpa [letter,high] using more⟩

private theorem excess {L R : List ℤ} {e p : ℕ}
    (rep : isRepR R p (e+1) = true) (later : OftenEnds L ((e : ℤ)::R)) : False := by
  obtain ⟨n,large,seen⟩ := later (L.length+1)
  let t := n-1-L.length
  have idx : n-1=L.length+t := by dsimp [t]; omega
  have first := seen.2 0 (by simp)
  simp only [Nat.sub_zero,List.getElem?_cons_zero,Option.some.injEq] at first
  rw [idx,word_generated] at first
  have out : k (S L t) = e := Int.ofNat.inj first
  have before : Ends (word L) R (L.length+t) := by
    have fit := seen.1
    simp only [List.length_cons] at fit
    refine ⟨by omega,fun j hj => ?_⟩
    have prev := seen.2 (j+1) (by simp; omega)
    simpa only [List.getElem?_cons_succ,show n-1-(j+1)=L.length+t-1-j by omega] using prev
  obtain ⟨A,U,ne,eq⟩ := witness_of_isRepR rep
  obtain ⟨F,cut⟩ := suffix_at before
  have lower : e+1 ≤ k R.reverse := le_csSup (bddAbove_exponents _) ⟨A,U,ne,eq⟩
  have cap := suffix_k_le F R.reverse
  rw [cut,out] at cap
  omega

inductive Tree where
  | square
  | power (p : ℕ)
  | forced (child : Tree)
  | split (two three : Tree)
deriving Inhabited

/-- A power leaf checks the letter emitted immediately after that power. -/
def check (q : ℕ) : Tree → List ℤ → Bool
  | .square, R => decide (2*q ≤ R.length) &&
      !(List.range q).any (fun j => isRepR R (j+1) 2)
  | .power p, e::R => isRepR R p (e.toNat+1) && decide (0 ≤ e)
  | .power _, [] => false
  | .forced c, R => transfers R && check q c (2::R)
  | .split a b, R => check q a (2::R) && check q b (3::R)

theorem excludes {L : List ℤ} {q N B : ℕ} (ne : L ≠ [])
    (never : ∀ n, k (S L n) ≠ 1)
    (bin : ∀ t ≥ N, k (S L t)=2 ∨ k (S L t)=3)
    (sq : ∀ t ≥ B, ∃ U : List ℤ, U ≠ [] ∧ U.length ≤ q ∧ U++U <:+ S L t)
    (c : Tree) (R : List ℤ) (ok : check q c R=true) : ¬ OftenEnds L R := by
  induction c generalizing R with
  | square =>
    intro often
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨n,late,seen⟩ := often (L.length+B)
    let t := n-L.length
    have idx : n=L.length+t := by dsimp [t]; omega
    rw [idx] at seen
    obtain ⟨U,un,le,sub⟩ := sq t (by dsimp [t]; omega)
    have root := List.suffix_of_suffix_length_le sub (suffix_at seen)
      (by simp only [List.length_append,List.length_reverse]; omega)
    obtain ⟨F,eq⟩ := root
    have hit := isRepR_of_witness un (by decide : 1 ≤ 2)
      (show R.reverse=F++(List.replicate 2 U).flatten by simpa [List.replicate_succ] using eq.symm)
    rw [List.reverse_reverse] at hit
    have pos := List.length_pos_iff.mpr un
    have yes : (List.range q).any (fun j => isRepR R (j+1) 2)=true := List.any_eq_true.mpr
      ⟨U.length-1,List.mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel pos]⟩
    simp [yes] at ok
  | power p =>
    cases R with
    | nil => contradiction
    | cons e R =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      have eq : (e.toNat : ℤ) = e := Int.toNat_of_nonneg ok.2
      intro often
      exact excess ok.1 (by simpa only [eq] using often : OftenEnds L ((e.toNat : ℤ)::R))
  | forced c ih =>
    simp only [check,Bool.and_eq_true] at ok
    exact fun often => ih _ ok.2 (recurrent_two_extension L R ne never often ok.1)
  | split a b ih₁ ih₂ =>
    simp only [check,Bool.and_eq_true] at ok
    intro often
    exact (extension bin often).elim (ih₁ _ ok.1) (ih₂ _ ok.2)

end RecurrentCover
