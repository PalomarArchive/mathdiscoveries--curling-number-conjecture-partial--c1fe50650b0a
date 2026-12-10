# Theorem Classification and Claims Outside the Compared Lean 4 Statements

The Curling Number Conjecture (Sloane, `arXiv:0805.2128`, Section 5; Chaffin and Sloane, `arXiv:0912.2382`, Conjecture 1; credited to van de Bult, Gijswijt, Linderman, Sloane, and Wilks, J. Integer Sequences 10 (2007), Article 07.1.2, `arXiv:math/0602498`) remains open. This package does not prove it; `CurlingNumberPartial.CurlingNumberConjecture` is stated in `Challenge.lean` and never assumed.

## 0. Classification of the 14 Compared Theorems (212 Verified Declarations)

All 14 compared theorems specified in `Challenge.lean` and `comparator.json` are proved in `Solution.lean` and the `CurlingNumberPartial` library under Lean 4 + Mathlib (`v4.35.0`) with zero `sorry`, zero `native_decide`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only (`212` `#print axioms` declarations explicitly listed in `Verify.lean`); `Challenge.lean` intentionally holds the 14 `sorry` specification placeholders required by Palomar Comparator. Never treat the 212 verified declarations (or an intermediate source-bank declaration count such as 51) or all 14 compared theorems as independent new results. The 14 compared theorems partition strictly as `5 + 1 + 4 + 4 = 14`:

- **5 independent compared theorems (absent from the cited prior work `arXiv:math/0602498`, `arXiv:0805.2128`, `arXiv:0912.2382`, `arXiv:1212.6102`, Zenodo `24703427`/`24711952`/`24711964`, and the dated 2026-12-10 companion literature search log):** `T3` `reaches_one_of_missing_232223_int` (proved by combining `T2`'s mandatory recurrence with `initial_factor_or_hit` and the kernel-checked `first_232223_test` certificate showing that any first post-seed occurrence of `2,3,2,2,2,3` forces a `1`; contains, without step bounds, the reach-1 statements of `doi:10.5281/zenodo.24703427`, `doi:10.5281/zenodo.24711952`, and `doi:10.5281/zenodo.24711964`), `T8` `reaches_one_of_eventual_squares_thirteen`, `T9` `reaches_one_of_bounded_exact_three_periods`, `T13` `reaches_one_from_record_root`, and `T14` `reaches_one_after_cube_record_iff`.
- **1 conditional recurrence engine (vacuous if the conjecture holds):** `T2` `recurrent_222322232` (recurrence input to `T3`, paired there with `initial_factor_or_hit` and `first_232223_test`; hypothesis satisfiable iff `¬ CurlingNumberConjecture`, certified via `recurrent_222322232_cond`).
- **4 internal corollaries inside this deposit (not double-counted as independent):** `T1` `recurrent_2223222` (follows from `T2` at bound `B + 2`; also vacuous if the conjecture holds, certified via `recurrent_2223222_cond`), `T4` `reaches_one_of_missing_32223` (logically implied by `T3`, where `{2, 3}` is redundant in that alternative deduction, though the shipped Lean proof in `Bank/ReachesOneOfMissing32223.lean` uses `{2, 3}` directly to constrain outputs and transfer `3,2,2,2,3` back to the seed via `factor_in_binary_seed`), `T5` `reaches_one_of_missing_three_twos_then_three` (corollary of `T3`), and `T6` `reaches_one_of_no_adjacent_two_three` (corollary of `T3`).
- **4 theorems derivable from prior work (`arXiv:math/0602498`, not printed there for arbitrary seeds; not claimed as new):** `T7` `curling_number_conjecture_of_no_consecutive_large_values` (`arXiv:math/0602498` §5.1 plus append bound; also a corollary of `T6`), `T10` `fourth_power_root_le_eighty_five` (`arXiv:math/0602498` §4.6 position `343` in `A^(3)` and §3; holds for arbitrary seed lengths), `T11` `binary_run_has_crossing_cube` (`arXiv:math/0602498` §4.6 position `42` in `A^(2)`), and `T12` `high_excursions_agree` (`arXiv:math/0602498` §3 adapting Lemma 3 and Theorem 4; related to `arXiv:1212.6102` Theorem 23, which assumes the conjecture, while `T12` does not; holds for arbitrary seed lengths).

### Caveat on `T8`, `T9`, and `T14`

- `T8` (`reaches_one_of_eventual_squares_thirteen`) and `T9` (`reaches_one_of_bounded_exact_three_periods`) remain in implication form in `Challenge.lean` so they admit finite pre-1 orbit witnesses in `Sanity.lean` (both witnessed on `[2, 2, 2, 3, 2, 2]`, tail `8`, curling numbers `2, 3, 2, 2, 2, 3, 3, 2, 1`; this length-6 seed and its 14-term, 8-append pre-1 orbit are already documented in Table 10 of van de Bult et al., `arXiv:math/0602498` v1 [read in full], and Section 5 of Sloane, *Eight Hateful Sequences*, `arXiv:0805.2128` v1 [Section 5 and front matter read; the other seven sections were not read], so the contribution here on that example is the formal verification of the two guarded premises for `T8` and `T9`, not the orbit itself). However, for every orbit that reaches `1`, their pre-1 guard (`∀ i ≤ t, k (S L i) ≠ 1` for `T8`; `∀ t < n, k (S L t) ≠ 1` for `T9`) activates only on the finite prefix before/up to the first `1`, so the premise holds automatically once `B` or `N` passes that stage. Their substantive mathematical content is their equivalent contrapositives constraining any nonempty orbit that never reaches `1` (ruling out eventual terminal squares of nonempty root length `≤ 13`, and ruling out eventual bounded-root terminal cubes at curling number `3`).
- `T14` (`reaches_one_after_cube_record_iff`) is witnessed in `Sanity.lean` by the orbit of `[1]` at stage `44`, where both sides of the equivalence are false (`k (S [1] 45) = 2`). No instance with both sides true has been exhibited.

## Excluded Results from the Source Formalization

The source formalization proved six further results that were left out of the compared set. Each is listed below with its concrete reason.

### 1. `eventually_binary_of_short_squares` (vacuous hypotheses)

- **Statement:** if a nonempty integer orbit never reaches one and every late state ends in a square `Q ++ Q` with `1 ≤ Q.length ≤ 9`, then all late curling numbers are `2` or `3`.
- **Barrier:** the hypotheses cannot hold together. The compared theorem `reaches_one_of_eventual_squares_thirteen` (`T8`) shows that an orbit whose late states all end in squares with root length at most `13` reaches one, contradicting `never`. The theorem is true but says nothing, so it was not compared.

### 2. `curling_number_conjecture_of_eventually_bounded_witness`, `curling_number_conjecture_of_eventually_le_two`, `bounded_higher_witness_iff_low_gaps`, `unconditional_global_record_jump_dichotomy` (no certified non-vacuity)

- **Statements:** each is a criterion about an orbit's eventual behaviour (attaining blocks of bounded length from some stage on; curling numbers eventually at most `2`; an equivalence for orbits with curling numbers bounded by `M`; a record-jump dichotomy for orbits with all curling numbers in `[2, M]`).
- **Barrier:** each hypothesis constrains the whole infinite orbit without a finite pre-1 guard. No finite computation can exhibit an orbit that satisfies it, and the hypothesis is not equivalent to `¬ CurlingNumberConjecture`, so neither a concrete witness nor a `↔ ¬ CurlingNumberConjecture` receipt is available. Rather than state them with no certificate that their hypotheses can hold, they were left out of this package.

### 3. `marked_cube_replay_forces_hit` (statement not auditable in plain language)

- **Statement:** a replay statement about marked terminal cubes, phrased through the fuel-bounded search predicates `FreshPower.possible` and `FreshPeriod.floorExtension` of the source formalization.
- **Barrier:** those predicates are bounded recursive searches whose meaning depends on the fuel parameter. A faithful plain-language rendering would have to restate the search procedure, so its statement could not be checked against an informal claim. It was left out of the compared set.

## What this package does not claim

- It does not prove the Curling Number Conjecture.
- It recovers **none** of the step bounds of Yi Yu's three 2026 Zenodo notes (`doi:10.5281/zenodo.24703427`, `doi:10.5281/zenodo.24711952`, `doi:10.5281/zenodo.24711964`). `T3` (and its corollaries `T4`, `T5`, `T6`, plus `T7`) establish existence of a stage with curling number `1` with no step bound.
- It does not claim `T1, T4, T5, T6` as independent results (they are internal corollaries inside this deposit), nor `T7, T10, T11, T12` as new results (they are derivable from `arXiv:math/0602498`).
