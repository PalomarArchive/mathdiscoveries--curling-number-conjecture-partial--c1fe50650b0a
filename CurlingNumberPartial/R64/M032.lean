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

@[expose] public section

namespace CurlingPartialR64.M032
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial.FloorRun

open _root_.CurlingNumberPartial
open CurlingPartialR64.M030.CurlingNumberPartial (floorSeq floorSeq_length floorSeq_unbounded)
open CurlingPartialR64.M031.CurlingTwoPositions (max_k_cut_after_letter)
/-- Suffix-monotonicity of curling number. -/
private theorem suffix_k_le (A T : List ℤ) : k T ≤ k (A ++ T) := by
  by_cases ht : T = []
  · subst ht
    have h0 := k_le_length []
    simp at h0
    omega
  obtain ⟨X, Y, hn, h⟩ := k_attained ht
  apply le_csSup (bddAbove_exponents (A ++ T))
  exact ⟨A ++ X, Y, hn, by conv_lhs => rw [h, ← List.append_assoc]⟩

/-- Block of `t` generated outputs starting from stage `i`. -/
noncomputable def runBlock (L : List ℤ) (i : ℕ) : ℕ → List ℤ
  | 0 => []
  | t + 1 => runBlock L i t ++ [Int.ofNat (k (S L (i + t)))]

theorem runBlock_length (L : List ℤ) (i t : ℕ) : (runBlock L i t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runBlock, ih]

theorem S_eq_append_runBlock (L : List ℤ) (i t : ℕ) :
    S L (i + t) = S L i ++ runBlock L i t := by
  induction t with
  | zero => simp [runBlock]
  | succ t ih =>
    rw [← Nat.add_assoc, S, runBlock, ih, List.append_assoc]

/-- After a late output `a`, any contiguous run of outputs `≥ a + 1` is forced to
match `floorSeq (a + 1)` term-by-term, independent of all earlier history. -/
theorem late_high_run_eq_floorSeq {L : List ℤ} {i a g : ℕ}
    (hlate : L.length ≤ i + 1) (hstart : k (S L i) = a)
    (hge : ∀ u < g, a + 1 ≤ k (S L (i + 1 + u))) :
    runBlock L (i + 1) g = floorSeq (a + 1) g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have hprev : runBlock L (i + 1) g = floorSeq (a + 1) g :=
      ih (fun u hu => hge u (by omega))
    have hword : S L (i + 1 + g) = (S L i ++ [Int.ofNat a]) ++ floorSeq (a + 1) g := by
      rw [S_eq_append_runBlock L (i + 1) g, hprev, S, hstart]
    have hcut := max_k_cut_after_letter (by omega : L.length ≤ i + 1 + g) hword
    have hstep : a + 1 ≤ k (S L (i + 1 + g)) := hge g (by omega)
    have hval : k (S L (i + 1 + g)) = max (a + 1) (k (floorSeq (a + 1) g)) := by
      rw [← hcut, max_eq_right hstep]
    simp only [runBlock, floorSeq, hprev, hval]

/-- Termwise version: each output inside a late run of values `≥ a + 1` after output `a`
equals the corresponding term of `floorSeq (a + 1)`. -/
theorem late_high_run_output_eq {L : List ℤ} {i a g : ℕ}
    (hlate : L.length ≤ i + 1) (hstart : k (S L i) = a)
    (hge : ∀ u ≤ g, a + 1 ≤ k (S L (i + 1 + u))) :
    k (S L (i + 1 + g)) = max (a + 1) (k (floorSeq (a + 1) g)) := by
  have hprev : runBlock L (i + 1) g = floorSeq (a + 1) g :=
    late_high_run_eq_floorSeq (g := g) hlate hstart (fun u hu => hge u (by omega))
  have hword : S L (i + 1 + g) = (S L i ++ [Int.ofNat a]) ++ floorSeq (a + 1) g := by
    rw [S_eq_append_runBlock L (i + 1) g, hprev, S, hstart]
  have hcut := max_k_cut_after_letter (by omega : L.length ≤ i + 1 + g) hword
  have hstep : a + 1 ≤ k (S L (i + 1 + g)) := hge g le_rfl
  rw [← hcut, max_eq_right hstep]

/-- When a late run of `≥ a + 1` outputs after output `a` terminates by dropping to `≤ a`
at offset `g`, the corresponding prefix `floorSeq (a + 1) g` must have curling number `≤ a`. -/
theorem late_high_run_return_k_le {L : List ℤ} {i a g : ℕ}
    (hlate : L.length ≤ i + 1) (hstart : k (S L i) = a)
    (hge : ∀ u < g, a + 1 ≤ k (S L (i + 1 + u)))
    (hret : k (S L (i + 1 + g)) ≤ a) :
    k (floorSeq (a + 1) g) ≤ a := by
  have hprev : runBlock L (i + 1) g = floorSeq (a + 1) g :=
    late_high_run_eq_floorSeq (g := g) hlate hstart hge
  have hword : S L (i + 1 + g) = S L (i + 1) ++ floorSeq (a + 1) g := by
    rw [S_eq_append_runBlock L (i + 1) g, hprev]
  have hle := suffix_k_le (S L (i + 1)) (floorSeq (a + 1) g)
  rw [← hword] at hle
  omega

/-- Uniform seed-independent return bound: for any threshold `a ≥ 1` and upper bound `K`,
there is a uniform constant `G` (independent of the seed `L`) such that after any late
output `a`, if all outputs stay `≤ K` for `G + 1` steps, an output `≤ a` must occur
within `< G` steps. -/
theorem late_return_uniform_bound (a K : ℕ) (ha : 1 ≤ a) :
    ∃ G : ℕ, ∀ (L : List ℤ) (i : ℕ), L.length ≤ i + 1 → k (S L i) = a →
      (∀ u ≤ G, k (S L (i + 1 + u)) ≤ K) →
      ∃ u < G, k (S L (i + 1 + u)) ≤ a := by
  by_cases hKa : K ≤ a
  · refine ⟨1, fun L i _ _ hbound => ⟨0, by omega, by have := hbound 0 (by omega); omega⟩⟩
  · obtain ⟨G, hG⟩ := floorSeq_unbounded (m := a + 1) (by omega) K
    refine ⟨G, fun L i hlate hstart hbound => ?_⟩
    by_contra hno
    push Not at hno
    have hge : ∀ u < G, a + 1 ≤ k (S L (i + 1 + u)) := fun u hu => hno u hu
    have hprev : runBlock L (i + 1) G = floorSeq (a + 1) G :=
      late_high_run_eq_floorSeq (g := G) hlate hstart hge
    have hword : S L (i + 1 + G) = (S L i ++ [Int.ofNat a]) ++ floorSeq (a + 1) G := by
      rw [S_eq_append_runBlock L (i + 1) G, hprev, S, hstart]
    have hcut := max_k_cut_after_letter (by omega : L.length ≤ i + 1 + G) hword
    have hcap := hbound G le_rfl
    omega

/-- Specialization to `a = 2`: in any late `K`-bounded orbit avoiding `1`, the distance
between consecutive `2`s is bounded by a uniform constant `G` independent of the seed,
every intervening run equals `floorSeq 3 g`, and every such run length satisfies
`k (floorSeq 3 g) ≤ 2`. -/
theorem late_two_gap_structure (K : ℕ) :
    ∃ G : ℕ, ∀ (L : List ℤ) (i : ℕ), L.length ≤ i + 1 → k (S L i) = 2 →
      (∀ u ≤ G, 2 ≤ k (S L (i + 1 + u)) ∧ k (S L (i + 1 + u)) ≤ K) →
      ∃ g < G, k (S L (i + 1 + g)) = 2 ∧
        runBlock L (i + 1) g = floorSeq 3 g ∧
        k (floorSeq 3 g) ≤ 2 := by
  classical
  obtain ⟨G, hG⟩ := late_return_uniform_bound 2 K (by omega)
  refine ⟨G, fun L i hlate hstart hbound => ?_⟩
  have hex : ∃ u < G, k (S L (i + 1 + u)) ≤ 2 :=
    hG L i hlate hstart (fun u hu => (hbound u hu).2)
  let g := Nat.find hex
  have hg_spec := Nat.find_spec hex
  have hg_lt : g < G := hg_spec.1
  have hg_le : k (S L (i + 1 + g)) ≤ 2 := hg_spec.2
  have hg_eq : k (S L (i + 1 + g)) = 2 := by
    have hlo := (hbound g (by omega)).1
    omega
  have hge : ∀ u < g, 3 ≤ k (S L (i + 1 + u)) := by
    intro u hu
    have hnot := Nat.find_min hex hu
    have hlo := (hbound u (by omega)).1
    by_contra hlt
    exact hnot ⟨by omega, by omega⟩
  exact ⟨g, hg_lt, hg_eq,
    late_high_run_eq_floorSeq (g := g) hlate hstart hge,
    late_high_run_return_k_le (g := g) hlate hstart hge hg_le⟩

end CurlingNumberPartial.FloorRun
