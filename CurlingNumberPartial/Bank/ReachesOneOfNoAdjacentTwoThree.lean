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

namespace CurlingPartialBank.ReachesOneOfNoAdjacentTwoThree

open CurlingNumberPartial

namespace CurlingNumberPartial.BoundedPeriod

end CurlingNumberPartial.BoundedPeriod

namespace CurlingNumberPartial.HalfSuffix

end CurlingNumberPartial.HalfSuffix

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

private theorem eventually_le_two (S₀ : List ℤ) (h : S₀ ≠ []) :
    ∃ m, k (S S₀ m) ≤ 2 := by
  by_contra hcontra
  push Not at hcontra
  have hge3 : ∀ m, 3 ≤ k (S S₀ m) := fun m => hcontra m
  have hnever : ∀ m, k (S S₀ m) ≠ 1 := fun m => by have := hge3 m; omega
  obtain ⟨M, hM⟩ :=
    CurlingPartialR64.M002.CurlingNumberPartial.bounded_of_never_one
      S₀ h hnever
  have hcube : ∀ n, S₀.length ≤ n →
      ∃ p, CurlingPartialR64.M001.CurlingNumberPartial.IsPow
        (word S₀) n p 3 := by
    intro n hn
    have h1 := power_of_le_k S₀ h (n - S₀.length) 3 (by decide) (hge3 (n - S₀.length))
    have heq : S₀.length + (n - S₀.length) = n := by omega
    rwa [heq] at h1
  obtain ⟨n, p, hn, hpow⟩ :=
    CurlingPartialR64.M001.CurlingNumberPartial.exists_high_pow hcube M
  have heq : S₀.length + (n - S₀.length) = n := by omega
  rw [← heq] at hpow
  have hle := le_k_of_isPow S₀ (n - S₀.length) p (M + 3) (by omega) hpow
  have hbound := hM (n - S₀.length)
  omega

/-- Every non-terminating orbit attains curling number `2` infinitely often. -/
private theorem two_infinitely_often (S₀ : List ℤ) (h : S₀ ≠ []) (hnever : ∀ n, k (S S₀ n) ≠ 1) :
    ∀ N, ∃ n ≥ N, k (S S₀ n) = 2 := by
  intro N
  obtain ⟨m, hm⟩ := eventually_le_two (S S₀ N) (S_ne_nil h N)
  refine ⟨N + m, Nat.le_add_right N m, ?_⟩
  have shift (t : ℕ) : S (S S₀ N) t = S S₀ (N+t) := by
    induction t with
    | zero => rfl
    | succ t ih => simp [S, ih]
  rw [shift] at hm
  have h1 := one_le_k (S_ne_nil h (N + m))
  have hne := hnever (N + m)
  omega

private theorem fresh_end_factor_in_seed (L : List ℤ) (hL : L ≠ []) (T : ℕ)
    (hs : ∀ t ≤ T, 2 ≤ k (S L t)) (w n : ℕ) (hn : n < L.length+T)
    (hw : w ≤ n)
    (hf : ∀ b, 0 < b → b ≤ w → word L (n-b) ≠ word L n) :
    ∃ j < L.length, w ≤ j ∧ ∀ b ≤ w, word L (j-b) = word L (n-b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hseed : n < L.length
    · exact ⟨n,hseed,hw,fun _ _ => rfl⟩
    obtain ⟨p,hp⟩ := power_of_le_k L hL (n+1-L.length) 2 (by decide) (hs _ (by omega))
    rw [show L.length+(n+1-L.length) = n+1 by omega] at hp
    obtain ⟨hpos,hfit,hper⟩ := hp
    have he := hper n (by omega) (by omega)
    have hpw : w < p := by
      by_contra! h
      exact hf p hpos h he.symm
    have copy (b : ℕ) (hb : b ≤ w) : word L ((n-p)-b) = word L (n-b) := by
      have h := hper (n-b) (by omega) (by omega)
      rwa [show n-b-p = n-p-b by omega, eq_comm] at h
    have hf' (b : ℕ) (hb : 0 < b) (hle : b ≤ w) :
        word L (n-p-b) ≠ word L (n-p) := by
      rw [copy b hle, ← he]
      exact hf b hb hle
    obtain ⟨j,hj,hwj,hc⟩ := ih (n-p) (by omega) (by omega) (by omega) hf'
    exact ⟨j,hj,hwj,fun b hb => (hc b hb).trans (copy b hb)⟩

/-- A never-one orbit makes the upward transition from two to three. -/
private theorem generates_two_three {L : List ℤ} (hne : L ≠ [])
    (never : ∀ n, k (S L n) ≠ 1) :
    ∃ n, k (S L n) = 2 ∧ k (S L (n+1)) = 3 := by
  obtain ⟨i,hi,ht⟩ := two_infinitely_often L hne never L.length
  have lower (n : ℕ) : 2 ≤ k (S L n) := by
    have := one_le_k (S_ne_nil hne n)
    have := never n
    omega
  by_contra! no
  have keep (j : ℕ) (hj : i ≤ j) (h2 : k (S L j) = 2) : k (S L (j+1)) = 2 := by
    have lo := lower (j+1)
    have hh := no j h2
    by_contra! ne
    have := CurlingPartialR64.M016.CurlingNumberPartial.HighChain.late_output_pred_ge
      L hne (n := j) (r := 3) (by omega) (by decide) (by omega)
    omega
  have h1 := keep i le_rfl ht
  have h2 := keep (i+1) (by omega) h1
  have h3 := keep (i+2) (by omega) h2
  have hw : S L (i+3) = S L i ++ (List.replicate 3 [2]).flatten := by
    change ((S L i ++ [Int.ofNat (k (S L i))]) ++ [Int.ofNat (k (S L (i+1)))]) ++
      [Int.ofNat (k (S L (i+2)))] = _
    simp [ht,h1,h2,List.append_assoc]
  have big : 3 ≤ k (S L (i+3)) :=
    le_csSup (bddAbove_exponents _) ⟨_, [2], by simp, hw⟩
  change k (S L (i+3)) = 2 at h3
  omega

/-- A nonempty integer seed omitting the consecutive letters two, three reaches one. -/
theorem reaches_one_of_no_adjacent_two_three (L : List ℤ) (hne : L ≠ [])
    (omits : ∀ j : ℕ, L[j]? = some (2 : ℤ) → L[j+1]? ≠ some (3 : ℤ)) :
    ∃ n, k (S L n) = 1 := by
  by_contra! never
  obtain ⟨i,h2,h3⟩ := generates_two_three hne never
  let n := L.length+(i+1)
  have last : word L n = 3 := by simp [n,word_generated,h3]
  have prev : word L (n-1) = 2 := by
    rw [show n-1 = L.length+i by simp [n],word_generated,h2]
    rfl
  have low (t : ℕ) : 2 ≤ k (S L t) := by
    have := one_le_k (S_ne_nil hne t)
    have := never t
    omega
  obtain ⟨j,hj,hpos,copy⟩ := fresh_end_factor_in_seed L hne (i+2)
    (fun t _ => low t) 1 n (by dsimp [n]; omega) (by dsimp [n]; omega) (by
      intro b hb hle
      have : b = 1 := by omega
      subst b
      rw [prev,last]
      decide)
  have seed (a : ℕ) (ha : a < L.length) : L[a]? = some (word L a) := by
    have h := S_getElem_eq_word L 0 a (by simpa [S] using ha)
    change L[a]'ha = _ at h
    rw [List.getElem?_eq_getElem ha,h]
  have first := copy 1 le_rfl
  have second := copy 0 (by decide)
  simp only [Nat.sub_zero] at second
  apply omits (j-1) (by rw [seed _ (by omega),first,prev])
  rw [show j-1+1 = j by omega,seed _ hj,second,last]

end CurlingMissingTransition

end CurlingPartialBank.ReachesOneOfNoAdjacentTwoThree
