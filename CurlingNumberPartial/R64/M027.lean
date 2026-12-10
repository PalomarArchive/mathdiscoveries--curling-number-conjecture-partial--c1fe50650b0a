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

@[expose] public section

namespace CurlingPartialR64.M027
open _root_.CurlingNumberPartial
namespace CurlingFirstFactors
open CurlingNumberPartial
open CurlingPartialR64.M019.CurlingFreshSuffix
open CurlingPartialR64.M022.CurlingNumberPartial.FastCurl
/-- The final d+1 letters already occur at an earlier endpoint of T. -/
def earlier (T : List ℤ) (d : ℕ) : Bool :=
  (List.range (T.length-1)).any fun j =>
    decide (d ≤ j) && (List.range (d+1)).all fun b => T[j-b]? == T[T.length-1-b]?

private theorem earlier_false (A T : List ℤ) {d : ℕ} (hd : d < T.length)
    (fresh : FreshTail (A++T) d) : earlier T d = false := by
  by_contra! h
  have existsCopy : ∃ j < T.length-1, d ≤ j ∧ ∀ b ≤ d, T[j-b]? = T[T.length-1-b]? := by
    simpa [earlier] using h
  obtain ⟨j,hj,hdj,eq⟩ := existsCopy
  obtain ⟨b,hb,ne⟩ := fresh.2 (A.length+j) (by simp; omega) (by omega)
  have e := eq b hb
  apply ne
  rw [List.length_append, show A.length+j-b = A.length+(j-b) by omega,
    show A.length+T.length-1-b = A.length+(T.length-1-b) by omega]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  simpa using e

private theorem hit_before (L : List ℤ) (fuel n : ℕ)
    (h : reachR (S L n).reverse fuel = true) :
    ∃ m < n+fuel, n ≤ m ∧ k (S L m) = 1 := by
  induction fuel generalizing n with
  | zero => simp [reachR] at h
  | succ f ih =>
    have hk := kR_eq (S L n).reverse
    rw [List.reverse_reverse] at hk
    by_cases e : k (S L n) = 1
    · exact ⟨n, by omega, le_rfl, e⟩
    · simp only [reachR,hk] at h
      rw [← S_succ_reverse] at h
      obtain ⟨m,hm,hl,he⟩ := ih (n+1) h
      exact ⟨m,by omega,by omega,he⟩

def terminal (d : ℕ) (T : List ℤ) : Bool :=
  earlier T d || (decide (2*d ≤ T.length) && reachR T.reverse (T.length-2*d+1))

/-- Test every possible binary left context by extending it only while needed. -/
def forced : ℕ → ℕ → List ℤ → Bool
  | 0, d, T => terminal d T
  | depth+1, d, T => terminal d T || (reachR T.reverse 64 &&
      forced depth d (2::T) && forced depth d (3::T))

private theorem base_sound (d : ℕ) (A T : List ℤ) (hd : d < T.length)
    (fresh : FreshTail (A++T) d) (h : terminal d T = true) :
    ∃ n, k (S (A++T) n) = 1 := by
  rw [terminal, earlier_false A T hd fresh] at h
  simp only [Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨m,hm,_,he⟩ := hit_before T (T.length-2*d+1) 0 h.2
  have eq := truncate_at_fresh_tail fresh
    (List.length_pos_iff.mp (show 0 < T.length by omega)) (t := m) (by omega)
  exact ⟨m,eq.2.trans he⟩

theorem forced_sound (depth d : ℕ) (A T : List ℤ)
    (hd : d < T.length) (fresh : FreshTail (A++T) d)
    (binary : ∀ x ∈ A, x = 2 ∨ x = 3) (test : forced depth d T = true) :
    ∃ n, k (S (A++T) n) = 1 := by
  induction depth generalizing A T with
  | zero => exact base_sound d A T hd fresh test
  | succ n ih =>
    rw [forced,Bool.or_eq_true] at test
    rcases test with h | h
    · exact base_sound d A T hd fresh h
    simp only [Bool.and_eq_true] at h
    induction A using List.reverseRecOn with
    | nil => simpa using exists_one_of_reachR T 64 0 h.1.1
    | append_singleton P a _ =>
      have ha := binary a (by simp)
      have hP : ∀ x ∈ P, x = 2 ∨ x = 3 := fun x hx =>
        binary x (List.mem_append_left _ hx)
      rw [List.append_assoc] at fresh ⊢
      rcases ha with rfl | rfl
      · exact ih P (2::T) (by simp; omega) fresh hP h.1.2
      · exact ih P (3::T) (by simp; omega) fresh hP h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem forced_32223 : forced 9 4 [3,2,2,2,3] = true := by decide +kernel

/-- The factor M ends at the zero-based position j in W. -/
def AtEnd (W M : List ℤ) (j : ℕ) : Prop :=
  j < W.length ∧ M.length ≤ j+1 ∧
  ∀ b < M.length, W[j-b]? = M[M.length-1-b]?

private theorem at_append_iff {W M : List ℤ} {a : ℤ} {j : ℕ} (hj : j < W.length) :
    AtEnd (W++[a]) M j ↔ AtEnd W M j := by
  simp only [AtEnd, List.length_append, List.length_singleton]
  constructor <;> rintro ⟨_,h,eq⟩
  · exact ⟨hj,h,fun b hb => (List.getElem?_append_left (by omega)).symm.trans (eq b hb)⟩
  · exact ⟨by omega,h,fun b hb => (List.getElem?_append_left (by omega)).trans (eq b hb)⟩

private theorem split_at_end {W M : List ℤ} (h : AtEnd W M (W.length-1)) (hm : M ≠ []) :
    W = W.take (W.length-M.length) ++ M := by
  have hm' := List.length_pos_iff.mpr hm
  obtain ⟨hw,hfit,eq⟩ := h
  have size : M.length ≤ W.length := by omega
  have suf : W.drop (W.length-M.length) = M := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have e := eq (M.length-1-i) (by omega)
      rw [show W.length-1-(M.length-1-i) = W.length-M.length+i by omega,
        show M.length-1-(M.length-1-i) = i by omega,
        List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem h2] at e
      simpa [List.getElem_drop,Nat.add_comm] using Option.some.inj e
  exact (List.take_append_drop (W.length-M.length) W).symm.trans (congrArg (_ ++ ·) suf)

private theorem iterate_add (L : List ℤ) (i j : ℕ) :
    S (S L i) j = S L (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [S, ih]

/-- A finite first-occurrence certificate propagates every later occurrence back to the seed. -/
theorem factor_in_binary_seed (L M : List ℤ) (depth : ℕ) (hm : M ≠ [])
    (cert : forced depth (M.length-1) M = true)
    (binary : ∀ x ∈ L, x = 2 ∨ x = 3) (never : ∀ n, k (S L n) ≠ 1)
    (n : ℕ) (occ : ∃ j, AtEnd (S L n) M j) : ∃ j, AtEnd L M j := by
  have pos := List.length_pos_iff.mpr hm
  have letter (i : ℕ) := CurlingPartialR64.M002.CurlingNumberPartial.output_in_seed_of_never_one L never i
  have alph (i : ℕ) : ∀ x ∈ S L i, x = 2 ∨ x = 3 := by
    induction i with
    | zero => exact binary
    | succ i ih =>
      intro x hx
      rcases List.mem_append.mp hx with old | new
      · exact ih x old
      · obtain rfl := List.mem_singleton.mp new
        exact binary _ (letter i)
  induction n with
  | zero => exact occ
  | succ n ih =>
    apply ih
    by_contra absent
    let W := S L (n+1)
    obtain ⟨j,hj⟩ := occ
    by_cases old : j < (S L n).length
    · exact absent ⟨j,(at_append_iff old).mp hj⟩
    have len : W.length = (S L n).length+1 := by simp [W,S]
    have last : j = W.length-1 := by have := hj.1; change j < W.length at this; omega
    have hit : AtEnd W M (W.length-1) := last ▸ hj
    have fresh : FreshTail W (M.length-1) := by
      refine ⟨by have := hit.1; have := hit.2.1; omega, ?_⟩
      intro z hz dz
      by_contra! same
      have localHit : AtEnd W M z :=
        ⟨by omega,by omega,fun b hb => (same b (by omega)).trans (hit.2.2 b hb)⟩
      exact absent ⟨z,(at_append_iff (by omega : z < (S L n).length)).mp localHit⟩
    let A := W.take (W.length-M.length)
    have splitW : W = A++M := split_at_end hit hm
    have leftBin (x : ℤ) (hx : x ∈ A) := alph (n+1) x (by change x ∈ W; rw [splitW]; exact List.mem_append_left M hx)
    obtain ⟨t,he⟩ := forced_sound depth _ A M (by omega) (splitW ▸ fresh) leftBin cert
    apply never ((n+1)+t)
    rw [← iterate_add]
    change k (S W t) = 1
    rwa [splitW]

end CurlingFirstFactors
