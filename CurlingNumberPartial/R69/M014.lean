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

@[expose] public section

namespace CurlingPartialR69.M014
open _root_.CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M004.CurlingNumberPartial
open CurlingPartialR69.M005.CurlingNumberPartial
namespace CurlingNumberPartial

/-- A higher-power jump with a long root and boundary value r-1 has a
different phase, within the next r symbols, at which a short block attains r. -/
theorem short_power_within_first_phases (W X Y : List ℤ) (n r B : ℕ)
    (hr : 3 ≤ r) (hp : r < Y.length)
    (hstart : k (S W n) + 1 = r)
    (hpow : S W (n+Y.length) = X ++ (List.replicate r Y).flatten)
    (hshort : ∀ j < Y.length, ∃ U Z : List ℤ, Z ≠ [] ∧
      S W (n+j) = U ++ (List.replicate (k (S W (n+j))) Z).flatten ∧ Z.length ≤ B) :
    ∃ i, 0 < i ∧ i ≤ r ∧ k (S W (n+i)) = r ∧
      ∃ U Z : List ℤ, Z ≠ [] ∧ S W (n+i) = U ++ (List.replicate r Z).flatten ∧ Z.length ≤ B := by
  let t := fun j => k (S W (n+j))
  have he : r - 1 + 1 = r := by omega
  have hpred := letters_ge_of_generated_power W X Y (n+Y.length) (r-1) (by omega) (he.symm ▸ hpow)
  have htail : (List.range Y.length).map (fun j => (t j : ℤ)) = Y := by
    have h := hpow
    have hrep : (List.replicate r Y).flatten = (List.replicate (r-1) Y).flatten ++ Y := by
      conv_lhs => rw [← he,List.replicate_succ']
      simp
    rw [hrep, ← List.append_assoc,S_add] at h
    exact (List.append_inj' h (by simp)).2
  have hlo (i : ℕ) (hi : i < Y.length) : r-1 ≤ t i := by
    have hmem : (t i : ℤ) ∈ Y := htail ▸ List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    exact_mod_cast hpred _ hmem
  have hhit : ∃ j ≤ r, r ≤ t j := by
    by_contra! hmiss
    have hmap : (List.range r).map (fun j => (t j : ℤ)) = List.replicate r ((r-1 : ℕ) : ℤ) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have hj' := List.mem_range.mp hj
      have := hlo j (by omega)
      have := hmiss j (by omega)
      exact_mod_cast (show t j = r-1 by omega)
    have hs : S W (n+r) = S W n ++ (List.replicate r [((r-1 : ℕ) : ℤ)]).flatten := by
      rw [S_add,List.flatten_replicate_singleton]
      exact congrArg (S W n ++ ·) hmap
    exact (not_le_of_gt (hmiss r le_rfl)) (le_k_of_rep (by simp) hs)
  obtain ⟨j,hjr,hj⟩ := hhit
  have ht₀ : t 0 < r := by simpa [t] using (show k (S W n) < r by omega)
  obtain ⟨z,_,hz,hz₀,hz₁⟩ := exists_cross_up t r 0 ht₀ j (by omega) hj
  have hinc : t (z+1) ≤ t z + 1 := by
    simpa [t,Nat.add_assoc] using k_S_succ_le W (n+z)
  have hz' : t (z+1) = r := by omega
  obtain ⟨U,Z,hZ,hrep,hlen⟩ := hshort (z+1) (by omega)
  change S W (n+(z+1)) = U ++ (List.replicate (t (z+1)) Z).flatten at hrep
  exact ⟨z+1,by omega,by omega,hz',U,Z,hZ,hz' ▸ hrep,hlen⟩

end CurlingNumberPartial
