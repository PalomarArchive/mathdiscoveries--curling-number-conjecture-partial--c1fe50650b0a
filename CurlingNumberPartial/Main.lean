/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Bridge
public import CurlingNumberPartial.Bank.Recurrent2223222
public import CurlingNumberPartial.Bank.Recurrent222322232
public import CurlingNumberPartial.Bank.ReachesOneOfMissing232223Int
public import CurlingNumberPartial.Bank.ReachesOneOfMissing32223
public import CurlingNumberPartial.Bank.ReachesOneOfMissingThreeTwosThenThree
public import CurlingNumberPartial.Bank.ReachesOneOfNoAdjacentTwoThree
public import CurlingNumberPartial.Bank.CurlingNumberConjectureOfNoConsecutiveLargeValues
public import CurlingNumberPartial.Bank.ReachesOneOfEventualSquaresThirteen
public import CurlingNumberPartial.Bank.ReachesOneOfBoundedExactThreePeriods
public import CurlingNumberPartial.Bank.FourthPowerRootLeEightyFive
public import CurlingNumberPartial.Bank.BinaryRunHasCrossingCube
public import CurlingNumberPartial.Bank.HighExcursionsAgree
public import CurlingNumberPartial.Bank.ReachesOneFromRecordRoot
public import CurlingNumberPartial.Bank.ReachesOneAfterCubeRecordIff

set_option autoImplicit false

/-!
# Partial results on the curling number conjecture: main theorems

Each theorem below restates one proved result in the vocabulary of
`CurlingNumberPartial.Defs` and `CurlingNumberPartial.Vocab` (the curling
number `k`, the curling sequence `S`, `IsPow`, `word`, `promotedWord`, and the
plain `List` suffix and factor relations) and derives it from the proved
chain. These are the theorems compared in `Challenge.lean`.
-/

@[expose] public section

open CurlingNumberPartial

/-! Each compared theorem is declared under the root namespace `CurlingNumberPartial`
with an explicit self-contained type matching `Challenge.lean`. -/

/-! ## Mandatory recurrence -/

/-- In every nonempty integer orbit that never reaches curling number one, the
word `2,2,2,3,2,2,2` is a suffix of arbitrarily late states. -/
theorem CurlingNumberPartial.recurrent_2223222 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    ∀ B, ∃ t ≥ B, [2,2,2,3,2,2,2] <:+ S L t :=
  suffix_often L [2,2,2,3,2,2,2]
    (CurlingPartialBank.Recurrent2223222.CurlingMissingTransition.recurrent_2223222
      L hL never)

/-- In every nonempty integer orbit that never reaches curling number one, the
word `2,2,2,3,2,2,2,3,2` is a suffix of arbitrarily late states. -/
theorem CurlingNumberPartial.recurrent_222322232 (L : List ℤ) (hL : L ≠ []) (never : ∀ n, k (S L n) ≠ 1) :
    ∀ B, ∃ t ≥ B, [2,2,2,3,2,2,2,3,2] <:+ S L t :=
  suffix_often L [2,3,2,2,2,3,2,2,2]
    (CurlingPartialBank.Recurrent222322232.CurlingMissingTransition.recurrent_222322232
      L hL never)

/-! ## Forbidden-factor termination -/

/-- Every nonempty integer seed that does not contain `2,3,2,2,2,3` as a
contiguous factor eventually reaches curling number one. -/
theorem CurlingNumberPartial.reaches_one_of_missing_232223_int (L : List ℤ) (hL : L ≠ [])
    (omits : ¬ [2,3,2,2,2,3] <:+: L) : ∃ n, k (S L n) = 1 :=
  CurlingPartialBank.ReachesOneOfMissing232223Int.CurlingMissingTransition.reaches_one_of_missing_232223_int
    L hL fun ⟨_, h⟩ => omits (infix_of_atEnd h)

/-- Every nonempty seed with all entries in `{2, 3}` that does not contain
`3,2,2,2,3` as a contiguous factor eventually reaches curling number one. -/
theorem CurlingNumberPartial.reaches_one_of_missing_32223 (L : List ℤ) (hL : L ≠ [])
    (binary : ∀ x ∈ L, x = 2 ∨ x = 3) (omits : ¬ [3,2,2,2,3] <:+: L) :
    ∃ n, k (S L n) = 1 :=
  CurlingPartialBank.ReachesOneOfMissing32223.CurlingMissingTransition.reaches_one_of_missing_32223
    L hL binary fun ⟨_, h⟩ => omits (infix_of_atEnd h)

/-- Every nonempty integer seed that does not contain `2,2,2,3` as a
contiguous factor eventually reaches curling number one. -/
theorem CurlingNumberPartial.reaches_one_of_missing_three_twos_then_three (L : List ℤ) (hL : L ≠ [])
    (omits : ¬ [2,2,2,3] <:+: L) : ∃ t, k (S L t) = 1 := by
  refine CurlingPartialBank.ReachesOneOfMissingThreeTwosThenThree.CurlingMissingTransition.reaches_one_of_missing_three_twos_then_three
    L hL ?_
  rintro ⟨a, -, h2, h3⟩
  refine omits (infix_of_getElem? a fun c hc => ?_)
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c
  · simpa using h2 0 (by omega)
  · simpa using h2 1 (by omega)
  · simpa using h2 2 (by omega)
  · simpa using h3

/-- Every nonempty integer seed that does not contain `2,3` as a contiguous
factor eventually reaches curling number one. -/
theorem CurlingNumberPartial.reaches_one_of_no_adjacent_two_three (L : List ℤ) (hL : L ≠ [])
    (omits : ¬ [2,3] <:+: L) : ∃ n, k (S L n) = 1 := by
  refine CurlingPartialBank.ReachesOneOfNoAdjacentTwoThree.CurlingMissingTransition.reaches_one_of_no_adjacent_two_three
    L hL fun j h2 h3 => omits (infix_of_getElem? j fun c hc => ?_)
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c
  · simpa using h2
  · simpa using h3

/-- If the seed contains no two values `x` and `x + 1` with `x ≥ 2`, the
orbit eventually reaches curling number one. -/
theorem CurlingNumberPartial.curling_number_conjecture_of_no_consecutive_large_values
    (S₀ : List ℤ) (h : S₀ ≠ []) (hgap : ∀ x ∈ S₀, 2 ≤ x → x + 1 ∉ S₀) :
    ∃ m, k (S S₀ m) = 1 :=
  CurlingPartialBank.CurlingNumberConjectureOfNoConsecutiveLargeValues.CurlingNumberPartial.curling_number_conjecture_of_no_consecutive_large_values
    S₀ h hgap

/-! ## Unconditional excursion separation helpers -/

private theorem getElem_flatten_replicate {Y : List ℤ} {r j : ℕ} (hY : 0 < Y.length)
    (hj : j < (List.replicate r Y).flatten.length) :
    (List.replicate r Y).flatten[j] = Y[j % Y.length]'(Nat.mod_lt _ hY) := by
  induction r generalizing j with
  | zero => simp at hj
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.getElem_append]
    split_ifs with h
    · simp only [Nat.mod_eq_of_lt h]
    · simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hj
      rw [ih (by omega)]
      have hmod : (j - Y.length) % Y.length = j % Y.length :=
        (Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)).symm
      simp only [hmod]

private theorem k_le_k_append_left (P V : List ℤ) : k V ≤ k (P ++ V) := by
  by_cases hV : V = []
  · subst hV
    have h0 := k_le_length ([] : List ℤ)
    simp only [List.length_nil] at h0
    omega
  · obtain ⟨X, Y, hY, hrep⟩ := k_attained hV
    refine le_csSup (bddAbove_exponents (P ++ V)) ⟨P ++ X, Y, hY, ?_⟩
    exact (congrArg (P ++ ·) hrep).trans (List.append_assoc P X _).symm

private theorem promotedWord_length (a i : ℕ) : (promotedWord a i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [promotedWord, ih]

private theorem promotedWord_mem_ge (a i : ℕ) : ∀ x ∈ promotedWord a i, (a : ℤ) ≤ x := by
  induction i with
  | zero => simp [promotedWord]
  | succ i ih =>
    intro x hx
    simp only [promotedWord, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact_mod_cast le_max_left a (k (promotedWord a i))

/-- No terminal `(e + 1)`-power with `e ≥ a ≥ 1` and nonempty root can cross
back over an entry `k U < a` when every subsequent entry of `V` is at least `a`. -/
private theorem power_after_low_curling {U V X Y : List ℤ} {a e : ℕ}
    (ha : 1 ≤ a) (hae : a ≤ e) (hU : k U < a)
    (hV : ∀ x ∈ V, (a : ℤ) ≤ x) (hY : Y ≠ [])
    (hp : U ++ (k U : ℤ) :: V = X ++ (List.replicate (e + 1) Y).flatten) :
    (List.replicate (e + 1) Y).flatten <:+ V := by
  set T := (List.replicate (e + 1) Y).flatten
  set p := Y.length
  have hp_pos : 0 < p := List.length_pos_iff.mpr hY
  have hT_len : T.length = (e + 1) * p := by simp [T, p]
  have hlen := congrArg List.length hp
  simp only [List.length_append, List.length_cons, hT_len] at hlen
  have hX_le_drop : U.length + 1 ≤ X.length := by
    by_contra hlt
    have hX_le_U : X.length ≤ U.length := by omega
    have hread : ∀ i (hi : i < (U ++ (k U : ℤ) :: V).length), X.length ≤ i →
        (U ++ (k U : ℤ) :: V)[i]'hi = Y[(i - X.length) % p]'(Nat.mod_lt _ hp_pos) := by
      intro i hi hXi
      have hi' : i < (X ++ T).length := by rwa [← hp]
      have hopt : (U ++ (k U : ℤ) :: V)[i]? = (X ++ T)[i]? := congrArg (fun l => l[i]?) hp
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hopt
      rw [Option.some.inj hopt, List.getElem_append_right hXi]
      have hsub : i - X.length < T.length := by simp only [List.length_append] at hi'; omega
      exact getElem_flatten_replicate hp_pos hsub
    by_cases hVp : p ≤ V.length
    · have h1 := hread U.length (by simp) hX_le_U
      have h2 := hread (U.length + p) (by simp; omega) (by omega)
      have hmod : (U.length + p - X.length) % p = (U.length - X.length) % p := by
        rw [show U.length + p - X.length = (U.length - X.length) + p from by omega,
          Nat.add_mod_right]
      simp only [hmod] at h2
      have heq : (U ++ (k U : ℤ) :: V)[U.length]'(by simp) =
          (U ++ (k U : ℤ) :: V)[U.length + p]'(by simp; omega) := h1.trans h2.symm
      have hl1 : (U ++ (k U : ℤ) :: V)[U.length]'(by simp) = (k U : ℤ) := by simp
      have hidx : (U.length + p) - U.length = (p - 1) + 1 := by omega
      have hl2 : (U ++ (k U : ℤ) :: V)[U.length + p]'(by simp; omega) = V[p - 1]'(by omega) := by
        simp only [List.getElem_append_right (Nat.le_add_right U.length p), hidx,
          List.getElem_cons_succ]
      rw [hl1, hl2] at heq
      have hmem : (a : ℤ) ≤ V[p - 1]'(by omega) := hV _ (List.getElem_mem _)
      omega
    · have he_mul : e * p + p = (e + 1) * p := by ring
      have hpe : p ≤ e * p := Nat.le_mul_of_pos_left p (by omega)
      have hX_Uep : X.length + e * p ≤ U.length := by omega
      set Z := U.drop (U.length - p)
      have hZ_len : Z.length = p := by simp [Z]; omega
      have hZ_ne : Z ≠ [] := List.length_pos_iff.mp (by omega)
      have hU_eq : U = U.take (U.length - e * p) ++ (List.replicate e Z).flatten := by
        apply List.ext_getElem
        · simp [hZ_len]; omega
        · intro i hi1 hi2
          have htake_len : (U.take (U.length - e * p)).length = U.length - e * p := by
            simp
          by_cases hi_cut : i < U.length - e * p
          · rw [List.getElem_append_left (by omega), List.getElem_take]
          · rw [List.getElem_append_right (by omega)]
            have hrep_get := getElem_flatten_replicate (Y := Z) (r := e)
              (j := i - (U.take (U.length - e * p)).length) (by omega)
              (by simp [hZ_len, htake_len]; omega)
            rw [hrep_get]
            have hmod_lt : (i - (U.length - e * p)) % p < p := Nat.mod_lt _ hp_pos
            simp only [htake_len, hZ_len, Z, List.getElem_drop]
            set d := i - (U.length - e * p)
            set i' := U.length - p + d % p
            have hdiv_lt : d / p < e := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by omega)
            have hdiv_eq : p * (d / p) + d % p = d := Nat.div_add_mod d p
            have hi'_eq : i' - X.length = (i - X.length) + (e - 1 - d / p) * p := by
              have hm1 : (e - 1 - d / p) * p + (d / p) * p + p = e * p := by
                calc (e - 1 - d / p) * p + (d / p) * p + p
                    = ((e - 1 - d / p) + d / p + 1) * p := by ring
                  _ = e * p := by rw [show e - 1 - d / p + d / p + 1 = e from by omega]
              have hm2 : (d / p) * p = p * (d / p) := Nat.mul_comm _ _
              omega
            have hmod : (i' - X.length) % p = (i - X.length) % p := by
              rw [hi'_eq, Nat.add_mul_mod_self_right]
            have hi'_lt : i' < U.length := by omega
            have hr1 := hread i (by simp; omega) (by omega)
            have hr2 := hread i' (by simp; omega) (by omega)
            rw [List.getElem_append_left hi1] at hr1
            rw [List.getElem_append_left hi'_lt] at hr2
            rw [hr1, hr2]
            simp only [hmod]
      have hle : e ≤ k U :=
        le_csSup (bddAbove_exponents U) ⟨U.take (U.length - e * p), Z, hZ_ne, hU_eq⟩
      omega
  refine ⟨X.drop (U.length + 1), ?_⟩
  have hdrop := congrArg (List.drop (U.length + 1)) hp
  have hlhs : (U ++ (k U : ℤ) :: V).drop (U.length + 1) = V := by
    simp [List.drop_append]
  rw [hlhs, List.drop_append_of_le_length hX_le_drop] at hdrop
  exact hdrop.symm

/-- Starting right after any stage with curling number below `a ≥ 1`, an orbit
agrees with `promotedWord a` for as long as its curling numbers stay at least `a`. -/
private theorem high_excursion_eq_promoted (W : List ℤ) (n a t : ℕ)
    (ha : 1 ≤ a) (hl : k (S W n) < a) (hW : ∀ i < t, a ≤ k (S W (n + 1 + i))) :
    ∀ i ≤ t, S W (n + 1 + i) = S W (n + 1) ++ promotedWord a i := by
  intro i hi
  induction i with
  | zero => simp [promotedWord]
  | succ i ih =>
    have ih' := ih (by omega)
    set V := promotedWord a i
    have hcut : S W (n + 1 + i) = S W n ++ (k (S W n) : ℤ) :: V := by
      simpa [S, V, List.append_assoc] using ih'
    have hk_ge : max a (k V) ≤ k (S W (n + 1 + i)) := by
      refine max_le (hW i (by omega)) ?_
      rw [ih']
      exact k_le_k_append_left (S W (n + 1)) V
    have hk_le : k (S W (n + 1 + i)) ≤ max a (k V) := by
      by_cases hle : k (S W (n + 1 + i)) ≤ a
      · exact hle.trans (le_max_left _ _)
      · set e := k (S W (n + 1 + i)) - 1
        have hne : S W (n + 1 + i) ≠ [] := by rw [hcut]; simp
        obtain ⟨X, Y, hY, hp⟩ := k_attained hne
        rw [show k (S W (n + 1 + i)) = e + 1 from by omega] at hp
        obtain ⟨Q, hQ⟩ := power_after_low_curling ha (by omega) hl
          (promotedWord_mem_ge a i) hY (hcut.symm.trans hp)
        have hkv : e + 1 ≤ k V := le_csSup (bddAbove_exponents V) ⟨Q, Y, hY, hQ.symm⟩
        exact (show k (S W (n + 1 + i)) ≤ e + 1 from by omega).trans (hkv.trans (le_max_right _ _))
    have hk_eq : k (S W (n + 1 + i)) = max a (k V) := le_antisymm hk_le hk_ge
    rw [show n + 1 + (i + 1) = n + 1 + i + 1 from by omega, S, hk_eq, ih']
    simp [promotedWord, V, List.append_assoc]

/-! ## Period bounds -/

/-- Equivalent by contraposition to a constraint on any nonempty integer orbit
that never reaches curling number one: in every such orbit, arbitrarily late
states have no terminal square of nonempty root length at most `13`. Written as
an implication, if from some stage `B` onward every state `S L t` with no
earlier or current curling number `1` (`∀ i ≤ t, k (S L i) ≠ 1`) ends in a
square `Q ++ Q` with `Q` nonempty and `Q.length ≤ 13`, then `L` reaches `1`.
(For any seed that already reaches `1`, the guard activates only on the finite
prefix strictly before the first `1`, so the premise holds automatically for
every `B` past that stage.) -/
theorem CurlingNumberPartial.reaches_one_of_eventual_squares_thirteen (L : List ℤ) (ne : L ≠ [])
    (bounded : ∃ B, ∀ t ≥ B, (∀ i ≤ t, k (S L i) ≠ 1) →
      ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q ++ Q <:+ S L t) :
    ∃ t, k (S L t) = 1 :=
  CurlingPartialBank.ReachesOneOfEventualSquaresThirteen.ShortSquareOrbit.reaches_one_of_eventual_squares_thirteen
    L ne bounded

/-- Equivalent by contraposition to a constraint on any nonempty integer orbit
that never reaches curling number one: for every bound `P`, arbitrarily late
states of curling number `3` in such an orbit have every terminal cube root of
length strictly greater than `P`. Written as an implication, if from some stage
`N` onward every state `S L n` with `k (S L n) = 3` and no earlier curling
number `1` (`∀ t < n, k (S L t) ≠ 1`) ends in a cube `Y ++ Y ++ Y` with `Y`
nonempty and `Y.length ≤ P`, then `L` reaches `1`. (For any seed that already
reaches `1`, the guard activates only on the finite prefix up to the first `1`,
so the premise holds automatically for every `N` past that stage.) -/
theorem CurlingNumberPartial.reaches_one_of_bounded_exact_three_periods (L : List ℤ) (hne : L ≠ [])
    (N P : ℕ) (bounded : ∀ n ≥ N, k (S L n) = 3 → (∀ t < n, k (S L t) ≠ 1) →
      ∃ Y : List ℤ, Y ≠ [] ∧ Y.length ≤ P ∧ (Y ++ Y ++ Y) <:+ S L n) :
    ∃ n, k (S L n) = 1 :=
  CurlingPartialBank.ReachesOneOfBoundedExactThreePeriods.CurlingNumberPartial.ExactThree.reaches_one_of_bounded_exact_three_periods
    L hne N P bounded

/-- After any stage `n` with curling number below `3` (with no restriction on
`W.length`), if every later curling number up to stage `m` is at most `4`, then
every terminal fourth power of `S W m` has root length at most `85`. Derivable
from the level-3 sequence of van de Bult et al. (arXiv:math/0602498, §§3, 4.6). -/
theorem CurlingNumberPartial.fourth_power_root_le_eighty_five {W X Y : List ℤ} {n m : ℕ}
    (hl : k (S W n) < 3) (hnm : n < m)
    (hb : ∀ j, n < j → j ≤ m → k (S W j) ≤ 4)
    (hp : S W m = X ++ (List.replicate 4 Y).flatten) : Y.length ≤ 85 := by
  by_cases hY : Y = []
  · simp [hY]
  have hkm : 4 ≤ k (S W m) := le_csSup (bddAbove_exponents (S W m)) ⟨X, Y, hY, hp⟩
  classical
  have hex : ∃ d ≤ m - n, k (S W (m - d)) < 3 :=
    ⟨m - n, le_rfl, by rwa [Nat.sub_sub_self hnm.le]⟩
  set d := Nat.find hex
  have hd_le : d ≤ m - n := (Nat.find_spec hex).1
  have hd_lt : k (S W (m - d)) < 3 := (Nat.find_spec hex).2
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.sub_zero] at hd_lt
    omega
  set n' := m - d
  set t := d - 1
  have hm_eq : m = n' + 1 + t := by omega
  have hge : ∀ i < t + 1, 3 ≤ k (S W (n' + 1 + i)) := by
    intro i hi
    by_contra hlt
    exact Nat.find_min hex (m := d - 1 - i) (by omega)
      ⟨by omega, by rw [show m - (d - 1 - i) = n' + 1 + i from by omega]; omega⟩
  have hS := high_excursion_eq_promoted W n' 3 t (by omega) hd_lt
    (fun i hi => hge i (by omega)) t le_rfl
  rw [← hm_eq] at hS
  have hcut : S W m = S W n' ++ (k (S W n') : ℤ) :: promotedWord 3 t := by
    simpa [S, List.append_assoc] using hS
  have hsuf : (List.replicate 4 Y).flatten <:+ promotedWord 3 t :=
    power_after_low_curling (a := 3) (e := 3) (by omega) le_rfl hd_lt
      (promotedWord_mem_ge 3 t) hY (hcut.symm.trans hp)
  have hlen : 4 * Y.length ≤ t := by
    have := hsuf.length_le
    simp [promotedWord_length] at this
    omega
  have ht_lt : t < 342 := by
    by_contra ht_ge
    have hS342 := high_excursion_eq_promoted W n' 3 (t + 1) (by omega) hd_lt hge 342 (by omega)
    have h4 := CurlingPartialR69.M026.CurlingCertificate.floor_three_exceeds_four
      (promotedWord 3) rfl (fun _ => rfl)
    have hk_ge : k (promotedWord 3 342) ≤ k (S W (n' + 1 + 342)) := by
      rw [hS342]
      exact k_le_k_append_left _ _
    have hk_le : k (S W (n' + 1 + 342)) ≤ 4 := hb (n' + 1 + 342) (by omega) (by omega)
    omega
  omega

/-- In any run of 42 consecutive curling numbers in `{2, 3}`, the orbit
first departs from the order-two promoted word at an offset `i < 41`, where
it emits 3, and every terminal cube at that stage has root length greater
than `i / 3`. -/
theorem CurlingNumberPartial.binary_run_has_crossing_cube {W : List ℤ} (j : ℕ)
    (hb : ∀ i ≤ 41, 2 ≤ k (S W (j+i)) ∧ k (S W (j+i)) ≤ 3) :
    ∃ i < 41, S W (j+i) = S W j ++ promotedWord 2 i ∧
      max 2 (k (promotedWord 2 i)) = 2 ∧ k (S W (j+i)) = 3 ∧
      ∀ X Y : List ℤ, Y ≠ [] → S W (j+i) = X ++ (List.replicate 3 Y).flatten →
        i < 3*Y.length := by
  have := CurlingPartialBank.BinaryRunHasCrossingCube.CurlingNumberPartial.binary_run_has_crossing_cube
    j hb
  simp only [chain_promotedWord_eq] at this
  exact this

/-- Two orbits, each immediately after any stage with curling number below
`a ≥ 1` (with no restriction on `A.length` or `B.length`), produce the same
curling numbers for as long as both stay at least `a`. Derivable by adapting
van de Bult et al. (arXiv:math/0602498, §3, Lemma 3 and Theorem 4). -/
theorem CurlingNumberPartial.high_excursions_agree (A B : List ℤ) (n m a t : ℕ)
    (ha : 1 ≤ a) (hla : k (S A n) < a) (hlb : k (S B m) < a)
    (hA : ∀ i < t, a ≤ k (S A (n+1+i)))
    (hB : ∀ i < t, a ≤ k (S B (m+1+i))) :
    ∀ i < t, k (S A (n+1+i)) = k (S B (m+1+i)) := by
  have eqA := high_excursion_eq_promoted A n a t ha hla hA
  have eqB := high_excursion_eq_promoted B m a t ha hlb hB
  intro i hi
  have h1 := eqA (i + 1) (by omega)
  have h2 := eqB (i + 1) (by omega)
  rw [show n + 1 + (i + 1) = n + 1 + i + 1 from by omega, S, eqA i (by omega),
    promotedWord, List.append_assoc] at h1
  rw [show m + 1 + (i + 1) = m + 1 + i + 1 from by omega, S, eqB i (by omega),
    promotedWord, List.append_assoc] at h2
  rw [eqA i (by omega), eqB i (by omega)]
  have h1' := List.append_cancel_left (List.append_cancel_left h1)
  have h2' := List.append_cancel_left (List.append_cancel_left h2)
  simp only [List.cons.injEq, and_true] at h1' h2'
  exact Int.ofNat.inj (h1'.trans h2'.symm)

/-- At a first terminal cube of minimal period `p` (where every earlier
cube-bearing stage has minimum terminal cube period at most `B`, and
`L.length ≤ B < p`), where `S L m = A ++ Y ++ Y ++ Y` with `Y.length = p` and
the curling number is 3: if the orbit of the bare cube `Y ++ Y ++ Y` reaches
one after `t` steps with `t + 6 B ≤ 3 p + 2`, then the full orbit reaches one
after the same `t` further steps. -/
theorem CurlingNumberPartial.reaches_one_from_record_root {L A Y : List ℤ} {m p B t : ℕ}
    (hL : L ≠ []) (hs : L.length ≤ B) (hp : B < p) (now : k (S L m) = 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (hlen : Y.length = p) (hw : S L m = A ++ (List.replicate 3 Y).flatten)
    (horizon : t+6*B ≤ 3*p+2) (bare : k (S (List.replicate 3 Y).flatten t) = 1) :
    k (S L (m+t)) = 1 := by
  have := @CurlingPartialBank.ReachesOneFromRecordRoot.CurlingRecordEscape.reaches_one_from_record_root
    L A Y m p B t
  rw [chain_word_eq] at this
  exact this hL hs hp now minimal earlier hlen hw horizon bare

/-- At a first terminal cube of minimal period `p` with `L.length ≤ B < p ≤ m`
(where every earlier cube-bearing stage has minimum terminal cube period at
most `B`), curling number 3 now and 2 one period earlier, the next state
reaches one exactly when its last `2 p` entries have curling number one. -/
theorem CurlingNumberPartial.reaches_one_after_cube_record_iff {L : List ℤ} {m p B : ℕ} (hL : L ≠ [])
    (hseed : L.length ≤ B) (hbig : B < p) (hstage : p ≤ m)
    (record : IsPow (word L) (L.length+m) p 3)
    (minimal : ∀ r, IsPow (word L) (L.length+m) r 3 → p ≤ r)
    (earlier : ∀ j < m, (∃ s, IsPow (word L) (L.length+j) s 3) →
      ∃ s ≤ B, IsPow (word L) (L.length+j) s 3)
    (now : k (S L m) = 3) (before : k (S L (m-p)) = 2) :
    k (S L (m+1)) = 1 ↔
      k ((S L (m+1)).drop ((S L (m+1)).length - 2*p)) = 1 := by
  have := @CurlingPartialBank.ReachesOneAfterCubeRecordIff.CurlingRecordTermination.reaches_one_after_cube_record_iff
    L m p B
  rw [chain_word_eq] at this
  exact this hL hseed hbig hstage record minimal earlier now before

