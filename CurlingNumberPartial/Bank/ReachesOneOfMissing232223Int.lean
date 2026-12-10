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
public import CurlingNumberPartial.R64.M103

@[expose] public section

namespace CurlingPartialBank.ReachesOneOfMissing232223Int

open CurlingNumberPartial

namespace CurlingMissingTransition

open CurlingNumberPartial
open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
private theorem S_prefix (L : List ℤ) {m m' : ℕ} (h : m ≤ m') :
    ∃ t : List ℤ, S L m' = S L m ++ t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨T,ht⟩ := ih (by omega)
    exact ⟨T ++ [Int.ofNat (k (S L (m+d)))], by
      change S L (m+d) ++ [_] = _
      conv_lhs => lhs; rw [ht]
      exact List.append_assoc _ _ _⟩

private theorem S_getElem_eq_word (L : List ℤ) (m i : ℕ) (hi : i < (S L m).length) :
    (S L m)[i] = word L i := by
  have hi2 : i < (S L (i + 1)).length := by rw [S_length]; omega
  suffices h : (S L m)[i]? = (S L (i + 1))[i]? by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at h
    exact Option.some.inj h
  by_cases hle : m ≤ i + 1
  · obtain ⟨t, ht⟩ := S_prefix L hle
    rw [ht, List.getElem?_append_left hi]
  · obtain ⟨t, ht⟩ := S_prefix L (show i + 1 ≤ m by omega)
    rw [ht, List.getElem?_append_left hi2]

private theorem power_of_le_k (L : List ℤ) (hL : L ≠ []) (m c : ℕ)
    (hc : 1 ≤ c) (hle : c ≤ k (S L m)) :
    ∃ p, IsPow (word L) (L.length+m) p c := by
  obtain ⟨X,Y,hy,hw⟩ := k_attained (S_ne_nil hL m)
  have hp := orbit_power_of_suffix hy hw (by omega)
  have hm := Nat.mul_le_mul_right Y.length hle
  exact ⟨Y.length,hp.1,hm.trans hp.2.1,fun i hi hh => hp.2.2 i hi (by omega)⟩

private theorem power_word_of_isPow (L : List ℤ) (m p r : ℕ) (hr : 1 ≤ r)
    (hpow : CurlingPartialR64.M001.CurlingNumberPartial.IsPow
      (word L) (L.length + m) p r) :
    ∃ X Y : List ℤ, Y ≠ [] ∧ S L m = X ++ (List.replicate r Y).flatten ∧ Y.length = p := by
  obtain ⟨hp, hlen, hper⟩ := hpow
  set n := L.length + m
  set W := S L m
  have hWn : W.length = n := S_length L m
  have hp_le_rp : p ≤ r * p := by
    have := Nat.mul_le_mul_right p hr
    simpa using this
  have hp_le_n : p ≤ n := le_trans hp_le_rp hlen
  set Y := W.drop (n - p)
  have hYlen : Y.length = p := by
    simp only [Y, List.length_drop, hWn]
    omega
  have hYne : Y ≠ [] := List.length_pos_iff.mp (by omega)
  have hshift : ∀ j, j < r → ∀ t, t < p →
      word L (n - (j + 1) * p + t) = word L (n - p + t) := by
    intro j
    induction j with
    | zero => intro _ t _; simp
    | succ j ih =>
      intro hj t ht
      have hmul : (j + 2) * p ≤ r * p := Nat.mul_le_mul_right p (by omega)
      have hmul1 : (j + 2) * p = (j + 1) * p + p := by ring
      have hle_n : (j + 2) * p ≤ n := le_trans hmul hlen
      have hle1 : (j + 1) * p ≤ n := by omega
      have hsub_add : n - (j + 1) * p + (j + 1) * p = n := Nat.sub_add_cancel hle1
      have hp_le_g : p ≤ (j + 1) * p := by
        have := Nat.mul_le_mul_right p (show 1 ≤ j + 1 by omega)
        simpa using this
      have harg1 : n - (j + 1) * p + t < n := by omega
      have harg2 : n + p ≤ n - (j + 1) * p + t + r * p := by
        calc n + p = (n - (j + 1) * p + (j + 1) * p) + p := by rw [hsub_add]
          _ = n - (j + 1) * p + (j + 2) * p := by omega
          _ ≤ n - (j + 1) * p + t + r * p := by omega
      have heq := hper (n - (j + 1) * p + t) harg1 harg2
      have hsub : n - (j + 1) * p + t - p = n - (j + 2) * p + t := by omega
      rw [hsub] at heq
      rw [← heq, ih (by omega) t ht]
  have hdrop : ∀ j, j ≤ r → W.drop (n - j * p) = (List.replicate j Y).flatten := by
    intro j
    induction j with
    | zero => intro _; simp [hWn]
    | succ j ih =>
      intro hj
      have hmul : (j + 1) * p ≤ r * p := Nat.mul_le_mul_right p hj
      have hmul1 : (j + 1) * p = j * p + p := by ring
      have hle_n : (j + 1) * p ≤ n := le_trans hmul hlen
      have hsplit : W.drop (n - (j + 1) * p) =
          (W.drop (n - (j + 1) * p)).take p ++ (W.drop (n - (j + 1) * p)).drop p :=
        (List.take_append_drop p _).symm
      rw [hsplit, List.replicate_succ, List.flatten_cons]
      congr 1
      · apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, hWn, hYlen]
          omega
        · intro t ht1 ht2
          have htp : t < p := by omega
          have hidx1 : n - (j + 1) * p + t < W.length := by rw [hWn]; omega
          have hidx2 : n - p + t < W.length := by rw [hWn]; omega
          have h1 : ((W.drop (n - (j + 1) * p)).take p)[t]'ht1 = W[n - (j + 1) * p + t]'hidx1 := by
            rw [List.getElem_take, List.getElem_drop]
          have h2 : Y[t]'ht2 = W[n - p + t]'hidx2 := by
            simp only [Y, List.getElem_drop]
          rw [h1, h2, S_getElem_eq_word L m _ hidx1, S_getElem_eq_word L m _ hidx2]
          exact hshift j (by omega) t htp
      · rw [List.drop_drop]
        have hidx : n - (j + 1) * p + p = n - j * p := by omega
        rw [hidx]
        exact ih (by omega)
  refine ⟨W.take (n - r * p), Y, hYne, ?_, hYlen⟩
  rw [← hdrop r le_rfl, List.take_append_drop]

private theorem le_k_of_isPow (L : List ℤ) (m p r : ℕ) (hr : 1 ≤ r)
    (hpow : CurlingPartialR64.M001.CurlingNumberPartial.IsPow
      (word L) (L.length + m) p r) : r ≤ k (S L m) := by
  obtain ⟨X,Y,hY,hw,_⟩ := power_word_of_isPow L m p r hr hpow
  exact le_csSup (bddAbove_exponents _) ⟨X,Y,hY,hw⟩

end CurlingMissingTransition

namespace CurlingMarkedCubes

open CurlingPartialR64.M001.CurlingNumberPartial
/-- Cubes at a cofinal set of marked endpoints force arbitrarily high powers
there if each cube also marks the endpoint one period earlier. -/
private theorem high_power_at_mark {α : Type*} (x : ℕ → α) (mark : ℕ → Prop) (N B : ℕ)
    (often : ∀ M, ∃ n ≥ M, mark n)
    (cubes : ∀ n ≥ N, mark n → ∃ p, IsPow x n p 3)
    (back : ∀ n p, mark n → IsPow x n p 3 → mark (n-p)) :
    ∃ n p, N ≤ n ∧ mark n ∧ IsPow x n p (B+3) := by
  classical
  have key (n : ℕ) : ∃ q, N ≤ n → mark n →
      IsPow x n q 3 ∧ ∀ s, IsPow x n s 3 → q ≤ s := by
    by_cases ok : N ≤ n ∧ mark n
    · let ex := cubes n ok.1 ok.2
      exact ⟨Nat.find ex,fun _ _ => ⟨Nat.find_spec ex,fun _ hs => Nat.find_min' ex hs⟩⟩
    · exact ⟨0,fun hn hm => (ok ⟨hn,hm⟩).elim⟩
  choose p hp using key
  have step (n : ℕ) (hn : N ≤ n) (hm : mark n) (hs : N ≤ n-p n) :
      mark (n-p n) ∧ p n ≤ p (n-p n) := by
    have hc := hp n hn hm
    have hm' := back n (p n) hm hc.1
    exact ⟨hm',cube_step hc.1 hc.2 (hp _ hs hm').1⟩
  have bound (n : ℕ) : N ≤ n → mark n → p n ≤ N := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hm
      have hc := (hp n hn hm).1
      obtain ⟨hp0,hlen,_⟩ := hc
      by_cases hs : N ≤ n-p n
      · have hh := step n hn hm hs
        exact hh.2.trans (ih _ (by omega) hs hh.1)
      · omega
  have main (c : ℕ) : ∀ M ≥ N, (∀ n ≥ M, mark n → p n ≤ c) →
      ∃ n q, N ≤ n ∧ mark n ∧ IsPow x n q (B+3) := by
    induction c with
    | zero =>
      intro M hM small
      obtain ⟨n,hn,hm⟩ := often M
      have := small n hn hm
      have := (hp n (by omega) hm).1.1
      omega
    | succ c ih =>
      intro M hM small
      by_cases ex : ∃ M' ≥ M, ∀ n ≥ M', mark n → p n ≤ c
      · obtain ⟨M', hM', hs⟩ := ex
        exact ih M' (by omega) hs
      · push Not at ex
        obtain ⟨n,hn,hm,hlarge⟩ := ex (M+(B+3)*(c+1)) (by omega)
        have he : p n = c+1 := by have := small n (by omega) hm; omega
        have chain (i : ℕ) (hi : i ≤ B) :
            mark (n-i*(c+1)) ∧ p (n-i*(c+1)) = c+1 := by
          induction i with
          | zero => simpa using And.intro hm he
          | succ i ih' =>
            obtain ⟨hm',he'⟩ := ih' (by omega)
            have hmul : (i+1)*(c+1) ≤ (B+3)*(c+1) := Nat.mul_le_mul_right _ (by omega)
            have eq : (i+1)*(c+1) = i*(c+1)+(c+1) := by ring
            have rem : n-i*(c+1)-p (n-i*(c+1)) = n-(i+1)*(c+1) := by rw [he',eq]; omega
            have st := step (n-i*(c+1)) (by omega) hm' (by rw [rem]; omega)
            rw [rem,he'] at st
            exact ⟨st.1,le_antisymm (small _ (by omega) st.1) st.2⟩
        refine ⟨n,c+1,by omega,hm,pow_of_chain B n (fun i hi => ?_) (by omega)⟩
        obtain ⟨hm',he'⟩ := chain i hi
        have hmul := Nat.mul_le_mul_right (c+1) (show i ≤ B+3 by omega)
        have hh := (hp _ (by omega) hm').1
        rwa [he'] at hh
  exact main N N le_rfl bound

end CurlingMarkedCubes

namespace CurlingMissingTransition

open CurlingNumberPartial
open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- A recurrent set of endpoints closed under backward cube periods has
arbitrarily late output two on every orbit avoiding one. -/
private theorem two_at_mark (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1)
    (mark : ℕ → Prop) (often : ∀ M, ∃ n ≥ M, mark n)
    (back : ∀ n p, mark n → IsPow (word L) n p 3 → mark (n-p)) (B : ℕ) :
    ∃ t ≥ B, mark (L.length+t) ∧ k (S L t) = 2 := by
  by_contra! h
  obtain ⟨K,hK⟩ :=
    CurlingPartialR64.M002.CurlingNumberPartial.bounded_of_never_one
      L hL never
  have cubes (n : ℕ) (hn : L.length+B ≤ n) (hm : mark n) :
      ∃ p, IsPow (word L) n p 3 := by
    let t := n-L.length
    have he : L.length+t = n := by dsimp [t]; omega
    have hh := h t (by dsimp [t]; omega) (he.symm ▸ hm)
    have lo := one_le_k (S_ne_nil hL t)
    have h1 := never t
    exact he ▸ power_of_le_k L hL t 3 (by decide) (by omega)
  obtain ⟨n,p,hn,_,pow⟩ := CurlingMarkedCubes.high_power_at_mark
    (word L) mark (L.length+B) K often cubes back
  have eq : L.length+(n-L.length) = n := by omega
  rw [← eq] at pow
  have := le_k_of_isPow L (n-L.length) p (K+3) (by omega) pow
  have := hK (n-L.length)
  omega

def EndsTwos (x : ℕ → ℤ) (d n : ℕ) : Prop :=
  d ≤ n ∧ ∀ j < d, x (n-1-j) = 2

private theorem ends_twos_back {x : ℕ → ℤ} {d n p : ℕ} (hd : d ≤ 2)
    (mark : EndsTwos x d n) (cube : IsPow x n p 3) : EndsTwos x d (n-p) := by
  obtain ⟨hp,hlen,period⟩ := cube
  refine ⟨by omega, ?_⟩
  intro j hj
  have hh := period (n-1-j) (by omega) (by omega)
  rw [show n-p-1-j = n-1-j-p by omega,← hh,mark.2 j hj]

private theorem recurrent_twos (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1)
    (d : ℕ) (hd : d ≤ 3) : ∀ M, ∃ n ≥ M, EndsTwos (word L) d n := by
  induction d with
  | zero =>
    intro M
    exact ⟨M,le_rfl,by simp [EndsTwos]⟩
  | succ d ih =>
    intro M
    obtain ⟨t,ht,mark,htwo⟩ := two_at_mark L hL never (EndsTwos (word L) d)
      (ih (by omega)) (fun _ _ hm hc => ends_twos_back (by omega) hm hc) M
    refine ⟨L.length+t+1,by omega,by have := mark.1; omega,?_⟩
    intro j hj
    cases j with
    | zero => simp [word_generated,htwo]
    | succ j =>
      rw [show L.length+t+1-1-(j+1) = L.length+t-1-j by omega]
      exact mark.2 j (by omega)

/-- A never-one orbit produces the consecutive factor 2,2,2,3 arbitrarily late. -/
private theorem recurrent_three_twos_then_three (L : List ℤ) (hL : L ≠ [])
    (never : ∀ n, k (S L n) ≠ 1) (B : ℕ) :
    ∃ t ≥ B, (∀ j < 3, k (S L (t+j)) = 2) ∧ k (S L (t+3)) = 3 := by
  obtain ⟨n,hn,hm⟩ := recurrent_twos L hL never 3 (by decide) (2*L.length+B+5)
  let t := n-L.length-3
  have eq : n = L.length+t+3 := by dsimp [t]; omega
  have vals (j : ℕ) (hj : j < 3) : k (S L (t+j)) = 2 := by
    have hh := hm.2 (2-j) (by omega)
    rw [show n-1-(2-j) = L.length+(t+j) by omega,word_generated] at hh
    exact Int.ofNat.inj hh
  have h0 := vals 0 (by decide)
  have h1 := vals 1 (by decide)
  have h2 := vals 2 (by decide)
  have hw : S L (t+3) = S L t ++ (List.replicate 3 [2]).flatten := by
    change ((S L t ++ [Int.ofNat (k (S L t))]) ++ [Int.ofNat (k (S L (t+1)))]) ++
      [Int.ofNat (k (S L (t+2)))] = _
    simp only [Nat.add_zero] at h0
    simp [h0,h1,h2,List.append_assoc]
  have lo : 3 ≤ k (S L (t+3)) := le_csSup (bddAbove_exponents _) ⟨_, [2], by simp, hw⟩
  refine ⟨t,by omega,vals,?_⟩
  by_contra! ne
  have := CurlingPartialR64.M016.CurlingNumberPartial.HighChain.late_output_pred_ge
    L hL (n := t+2) (r := 3) (by omega) (by decide)
    (show 4 ≤ k (S L (t+3)) by omega)
  omega

end CurlingMissingTransition

namespace CurlingRecurrentFactors

open CurlingPartialR64.M001.CurlingNumberPartial
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- The prefix of length n ends with the reverse of R. -/
def Ends (x : ℕ → ℤ) (R : List ℤ) (n : ℕ) : Prop :=
  R.length ≤ n ∧ ∀ b < R.length, some (x (n-1-b)) = R[b]?

/-- Check whether each period too short to transfer R conflicts within the overlap. -/
def transfers (R : List ℤ) : Bool :=
  (List.range R.length).all fun p =>
    decide (p = 0 ∨ R.length ≤ 2*p) ||
      (List.range (min (2*p) (R.length-p))).any fun b => R[b]? != R[p+b]?

private theorem ends_back {x : ℕ → ℤ} {R : List ℤ} {n p : ℕ} (test : transfers R = true)
    (h : Ends x R n) (cube : IsPow x n p 3) : Ends x R (n-p) := by
  obtain ⟨hp,hsize,period⟩ := cube
  have fit : R.length ≤ 2*p := by
    by_contra! short
    unfold transfers at test
    have eq := List.all_eq_true.mp test p (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,
      lt_min_iff] at eq
    rcases eq with bad | ⟨b,⟨hb,hb'⟩,ne⟩
    · omega
    have he := period (n-1-b) (by omega) (by omega)
    have en := h.2 b (by omega)
    have em := h.2 (p+b) (by omega)
    rw [show n-1-(p+b) = n-1-b-p by omega,← he] at em
    have same := en.symm.trans em
    simp [same] at ne
  refine ⟨by omega,fun b hb => ?_⟩
  have he := period (n-1-b) (by omega) (by omega)
  rw [show n-p-1-b = n-1-b-p by omega, ← he]
  exact h.2 b hb

private theorem ends_cons {x : ℕ → ℤ} {R : List ℤ} {n : ℕ} (h : Ends x R n) :
    Ends x (x n :: R) (n+1) := by
  refine ⟨by simp; have := h.1; omega,?_⟩
  intro b hb
  cases b with
  | zero => simp
  | succ b =>
    simp only [List.length_cons] at hb
    rw [show n+1-1-(b+1) = n-1-b by omega]
    exact h.2 b (by omega)

end CurlingRecurrentFactors

namespace CurlingMissingTransition
open CurlingNumberPartial
open CurlingRecurrentFactors
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
/-- Occurs arbitrarily late, with the endpoint measured in the absolute word. -/
def OftenEnds (L R : List ℤ) : Prop := ∀ B, ∃ n ≥ B, Ends (word L) R n

private theorem recurrent_two_extension (L R : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1)
    (often : OftenEnds L R) (test : transfers R = true) : OftenEnds L (2::R) := by
  intro B
  obtain ⟨t,ht,h,eq⟩ := two_at_mark L hL never (Ends (word L) R) often
    (fun _ _ hm hc => ends_back test hm hc) B
  refine ⟨L.length+t+1,by omega,?_⟩
  have out : word L (L.length+t) = (2 : ℤ) := by rw [word_generated,eq]; decide
  rw [← out]
  exact ends_cons h

private theorem recurrent_2223 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    OftenEnds L [3,2,2,2] := by
  intro B
  obtain ⟨t,ht,h,e⟩ := recurrent_three_twos_then_three L hL never B
  refine ⟨L.length+t+4,by omega,by change 4 ≤ _; omega,?_⟩
  intro b hb
  change b < 4 at hb
  rw [show L.length+t+4-1-b = L.length+(t+(3-b)) by omega,word_generated]
  have a := h 0 (by decide)
  have c := h 1 (by decide)
  have d := h 2 (by decide)
  interval_cases b <;> simp_all

/-- Every nonempty integer orbit avoiding one contains the word
2,2,2,3,2,2,2 arbitrarily late. -/
private theorem recurrent_2223222 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    OftenEnds L [2,2,2,3,2,2,2] := by
  apply recurrent_two_extension L _ hL never _ (by decide +kernel)
  apply recurrent_two_extension L _ hL never _ (by decide +kernel)
  exact recurrent_two_extension L _ hL never (recurrent_2223 L hL never) (by decide +kernel)

end CurlingMissingTransition

namespace CurlingMissingTransition
open CurlingNumberPartial
open CurlingRecurrentFactors
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
private theorem extend_after_three_twos (L R : List ℤ) (hL : L ≠ [])
    (freq : OftenEnds L (2::2::2::R)) : OftenEnds L (3::2::2::2::R) := by
  intro B
  obtain ⟨n,hn,h⟩ := freq (2*L.length+B+4)
  let i := n-L.length-3
  have idx : n = L.length+(i+3) := by dsimp [i]; omega
  have two (b : ℕ) (hb : b < 3) : k (S L (i+b)) = 2 := by
    have hh := h.2 (2-b) (by simp; omega)
    rw [show n-1-(2-b) = L.length+(i+b) by omega,word_generated] at hh
    interval_cases b <;> exact Int.ofNat.inj (Option.some.inj hh)
  have h0 := two 0 (by decide)
  have h1 := two 1 (by decide)
  have h2 := two 2 (by decide)
  have pow : S L (i+3) = S L i ++ (List.replicate 3 [2]).flatten := by
    change ((S L i ++ [Int.ofNat (k (S L i))]) ++ [Int.ofNat (k (S L (i+1)))]) ++
      [Int.ofNat (k (S L (i+2)))] = _
    simp only [Nat.add_zero] at h0
    simp [h0,h1,h2,List.append_assoc]
  have lo : 3 ≤ k (S L (i+3)) := le_csSup (bddAbove_exponents _) ⟨_,[2],by simp,pow⟩
  have three : k (S L (i+3)) = 3 := by
    by_contra! ne
    have hprev := CurlingPartialR64.M016.CurlingNumberPartial.HighChain.late_output_pred_ge L hL (n := i+2) (r := 3) (by omega) (by decide) (show 4 ≤ k (S L (i+3)) by omega)
    omega
  have out : word L n = (3 : ℤ) := by rw [idx,word_generated,three]; decide
  exact ⟨n+1,by omega,out ▸ ends_cons h⟩

/-- Every nonempty integer orbit avoiding one contains
2,2,2,3,2,2,2,3,2 arbitrarily late. -/
private theorem recurrent_222322232 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    OftenEnds L [2,3,2,2,2,3,2,2,2] := by
  apply recurrent_two_extension L _ hL never _ (by decide +kernel)
  exact extend_after_three_twos L [3,2,2,2] hL (recurrent_2223222 L hL never)

end CurlingMissingTransition

namespace CurlingMissingTransition

open CurlingNumberPartial
open CurlingPartialR64.M027.CurlingFirstFactors
/-- Every nonempty integer seed omitting the contiguous
factor 2,3,2,2,2,3 eventually reaches curling number one. -/
theorem reaches_one_of_missing_232223_int (L : List ℤ) (hL : L ≠ [])
    (absent : ¬ ∃ j, AtEnd L [2,3,2,2,2,3] j) : ∃ n, k (S L n) = 1 := by
  by_contra! never
  obtain ⟨n,hn,occ⟩ := recurrent_222322232 L hL never 9
  have seen : ∃ j, AtEnd (S L n) [2,3,2,2,2,3] j := by
    refine ⟨n-2,by rw [S_length]; omega,by change 6 ≤ _; omega,?_⟩
    intro b hb
    change b < 6 at hb
    have h := occ.2 (b+1) (by change b+1 < 9; omega)
    rw [List.getElem?_eq_getElem (by rw [S_length]; omega),S_getElem_eq_word,
      show n-2-b = n-1-(b+1) by omega]
    interval_cases b <;> exact h
  rcases CurlingPartialR64.M083.CurlingNumberPartial.FirstPowerFactor.initial_factor_or_hit
    (by decide) CurlingPartialR64.M081.CurlingNumberPartial.FreshPower.first_232223_test
    n seen with seed | ⟨i,_,one⟩
  · exact absent seed
  · exact never i one

end CurlingMissingTransition

end CurlingPartialBank.ReachesOneOfMissing232223Int
