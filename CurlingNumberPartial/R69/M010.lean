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

@[expose] public section

namespace CurlingPartialR69.M010
open _root_.CurlingNumberPartial
namespace CurlingNumberPartial

private theorem at_power (Y : List ℤ) (r i : ℕ) (hi : i < r*Y.length) :
    (List.replicate r Y).flatten[i]? = Y[i % Y.length]? := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    rw [List.replicate_succ,List.flatten_cons]
    rw [Nat.succ_mul] at hi
    by_cases h : i < Y.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · have h' : Y.length ≤ i := by omega
      rw [List.getElem?_append_right h', ih _ (by omega), ← Nat.mod_eq_sub_mod h']

private theorem reverse_pow (Y : List ℤ) (r : ℕ) :
    (List.replicate r Y).flatten.reverse = (List.replicate r Y.reverse).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih, List.replicate_succ']
    simp

private theorem extend_overlap {α : Type*} (f g : ℕ → α) (p q L : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hL : p+q ≤ L)
    (hf : ∀ i, f (i+p) = f i) (hg : ∀ i, g (i+q) = g i)
    (h : ∀ i < L, f i = g i) : ∀ i, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < L
    · exact h i hi
    · let j := i - (p+q)
      have he : i = j+p+q := by dsimp [j]; omega
      calc
        f i = f (j+q) := by rw [show i = (j+q)+p by omega, hf]
        _ = g (j+q) := ih _ (by omega)
        _ = g j := hg j
        _ = f j := (ih _ (by omega)).symm
        _ = f (j+p) := (hf j).symm
        _ = g (j+p) := ih _ (by omega)
        _ = g i := by rw [he, hg]

private theorem prefix_power_lift (X Y Z : List ℤ) (r : ℕ)
    (hr : 3 ≤ r ∨ r*Z.length ≤ (r-1)*Y.length) (hz : 0 < Z.length) (hzy : Z.length ≤ Y.length)
    (h : (List.replicate r Z).flatten <+: (List.replicate (r-1) Y).flatten ++ X) :
    (List.replicate r Z).flatten <+: (List.replicate r Y).flatten := by
  let p := Y.length
  let q := Z.length
  let f := fun i : ℕ => Y[i%p]?
  let g := fun i : ℕ => Z[i%q]?
  have hiag (i : ℕ) (hi : i < (r-1)*p) (hi' : i < r*q) : f i = g i := by
    have ht : i < (List.replicate r Z).flatten.length := by simpa [q] using hi'
    have hh := List.prefix_iff_getElem?.mp h i ht
    rw [List.getElem?_append_left (by simpa [p] using hi), at_power Y _ _ hi] at hh
    change Y[i % Y.length]? = Z[i % Z.length]?
    rw [← at_power Z r i hi', List.getElem?_eq_getElem ht]
    exact hh
  have hlift (i : ℕ) (hi : i < r*q) : f i = g i := by
    by_cases hs : r*q ≤ (r-1)*p
    · exact hiag i (lt_of_lt_of_le hi hs) hi
    · have hr3 : 3 ≤ r := hr.resolve_right hs
      have h2 : 2*p ≤ (r-1)*p := Nat.mul_le_mul_right _ (by omega)
      apply extend_overlap f g p q ((r-1)*p) (by dsimp [p]; omega) hz (by dsimp [p,q] at *; omega)
      · intro j; simp [f]
      · intro j; simp [g]
      · intro j hj; exact hiag j hj (by omega)
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have hi' : i < r*q := by simpa [q] using hi
  have hip : i < r*p := lt_of_lt_of_le hi' (Nat.mul_le_mul_left _ hzy)
  rw [at_power Y r i hip, ← List.getElem?_eq_getElem hi, at_power Z r i hi']
  exact hlift i hi'

/-- A shorter r-fold suffix at the preceding block boundary transfers to the
end of an r-fold power when r is at least three, or when the shorter power fits before the boundary. -/
theorem short_power_lifts_at_previous_boundary (X Y Z : List ℤ) (r : ℕ)
    (hr : 3 ≤ r ∨ r*Z.length ≤ (r-1)*Y.length) (hZ : Z ≠ []) (hzy : Z.length ≤ Y.length)
    (h : (List.replicate r Z).flatten <:+ X ++ (List.replicate (r-1) Y).flatten) :
    (List.replicate r Z).flatten <:+ (List.replicate r Y).flatten := by
  have hrev := h.reverse
  rw [List.reverse_append, reverse_pow, reverse_pow] at hrev
  have hh := prefix_power_lift X.reverse Y.reverse Z.reverse r (by simpa using hr)
    (by simpa using List.length_pos_iff.mpr hZ) (by simpa) hrev
  simpa [reverse_pow] using hh.reverse

/-- At a jump in shortest attaining period, either a square has period less
than twice the previous bound, or the curling number one period earlier was
exactly one less. -/
theorem jump_boundary_alternative (W X Y : List ℤ) (n r B : ℕ)
    (hY : Y ≠ []) (hBY : B < Y.length) (hr : 2 ≤ r)
    (hprev : 2 ≤ k (S W n))
    (hp : S W (n+Y.length) = X ++ (List.replicate r Y).flatten)
    (hshort : ∃ U Z : List ℤ, Z ≠ [] ∧
      S W n = U ++ (List.replicate (k (S W n)) Z).flatten ∧ Z.length ≤ B)
    (hbig : ∀ U Z : List ℤ, Z ≠ [] →
      S W (n+Y.length) = U ++ (List.replicate r Z).flatten → B < Z.length) :
    (r = 2 ∧ Y.length < 2*B) ∨ (3 ≤ r ∧ k (S W n) + 1 = r) := by
  obtain ⟨U,Z,hZ,hU,hZB⟩ := hshort
  let T := (List.replicate (r-1) Y).flatten
  have hprevword : S W n = X ++ T := by
    have hs := hp
    rw [CurlingPartialR69.M002.CurlingNumberPartial.S_add] at hs
    have hpow : (List.replicate r Y).flatten = T ++ Y := by
      conv_lhs => rw [show r = (r-1)+1 by omega, List.replicate_succ']
      simp [T]
    rw [hpow, ← List.append_assoc] at hs
    exact (List.append_inj' hs (by simp)).1
  have hge : r-1 ≤ k (S W n) :=
    CurlingPartialR69.M001.CurlingNumberPartial.le_k_of_rep hY hprevword
  by_cases hcase : r = 2 ∧ Y.length < 2*B
  · exact Or.inl hcase
  have hlt : k (S W n) < r := by
    by_contra! hle
    have hsplit : (List.replicate (k (S W n)) Z).flatten =
        (List.replicate (k (S W n)-r) Z).flatten ++ (List.replicate r Z).flatten := by
      rw [← List.flatten_append, List.replicate_append_replicate, Nat.sub_add_cancel hle]
    have htail : (List.replicate r Z).flatten <:+ X ++ T := by
      refine ⟨U ++ (List.replicate (k (S W n)-r) Z).flatten, ?_⟩
      rw [List.append_assoc, ← hsplit]
      exact hU.symm.trans hprevword
    have hr' : 3 ≤ r ∨ r*Z.length ≤ (r-1)*Y.length := by
      by_cases h : 3 ≤ r
      · exact Or.inl h
      · have he : r = 2 := by omega
        subst r
        right
        simpa using (show 2*Z.length ≤ Y.length by omega)
    obtain ⟨P,hP⟩ := short_power_lifts_at_previous_boundary X Y Z r hr' hZ (by omega) htail
    have hh := hbig (X ++ P) Z hZ (by rw [hp, ← hP, List.append_assoc])
    omega
  exact Or.inr ⟨by omega, by omega⟩

end CurlingNumberPartial
