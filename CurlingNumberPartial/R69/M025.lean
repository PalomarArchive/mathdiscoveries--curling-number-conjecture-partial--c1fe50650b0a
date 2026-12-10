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

@[expose] public section

namespace CurlingPartialR69.M025
open _root_.CurlingNumberPartial
open CurlingNumberPartial
open CurlingPartialR69.M001.CurlingNumberPartial
open CurlingPartialR69.M002.CurlingNumberPartial
open CurlingPartialR69.M007.CurlingNumberPartial
open CurlingPartialR69.M023.CurlingExcursion
namespace CurlingPowerBound

/-- If the promoted word of floor a exceeds a ceiling M at
length t, then after any sufficiently late output below a on a trajectory
bounded by M, every terminal power of exponent at least a+1 has total
length strictly below t. -/
theorem power_length_after_promoted_overshoot {W X Y : List ℤ} {a M n m e t : ℕ}
    (ha : 1 ≤ a) (haM : a ≤ M) (hn : W.length ≤ n+1)
    (hl : k (S W n) < a) (hb : ∀ j, n < j → j ≤ m → k (S W j) ≤ M)
    (ht : M < k (CurlingPartialR69.M023.CurlingExcursion.promotedWord a t)) (hnm : n < m) (he : a ≤ e)
    (hp : S W m = X ++ (List.replicate (e+1) Y).flatten) :
    (e+1) * Y.length < t := by
  classical
  let lows := (Finset.Ico n m).filter (fun j => k (S W j) < a)
  have hnmem : n ∈ lows := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hnm⟩, hl⟩
  let u := lows.max' ⟨n, hnmem⟩
  have humem : u ∈ lows := Finset.max'_mem _ _
  obtain ⟨hI, hu⟩ := Finset.mem_filter.mp humem
  obtain ⟨hnu, hum⟩ := Finset.mem_Ico.mp hI
  let d := m-(u+1)
  have hm : u+1+d = m := by dsimp [d]; omega
  have hd : d < t := by
    by_contra! hge
    have hhigh (i : ℕ) (hi : i < t) : a ≤ k (S W (u+1+i)) := by
      by_contra! hlow
      have hmem : u+1+i ∈ lows := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlow⟩
      have hle : u+1+i ≤ u := Finset.le_max' _ _ hmem
      omega
    have hout := (excursion_prefix ha (by omega : W.length ≤ u+1) hu hhigh).2
    have hcap := hb (u+1+t) (by omega) (by omega)
    omega
  let V := (List.range d).map (fun i => (k (S W (u+1+i)) : ℤ))
  have hsplit : S W (u+1+d) = S W (u+1) ++ V := S_add W (u+1) d
  rw [hm, S_succ] at hsplit
  have hcut : S W m = S W u ++ ((k (S W u) : ℤ) :: V) := by
    simpa [List.append_assoc] using hsplit
  have hlow : (k (S W u) : ℤ) < (e : ℤ) := by
    exact_mod_cast (show k (S W u) < e by omega)
  have hs := late_power_after_low_letter W (S W u) V X Y _ m e
    (by omega) (by omega) hlow hcut hp
  have hlen := hs.length_le
  simp only [V, List.length_map, List.length_range, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul] at hlen
  omega

end CurlingPowerBound
