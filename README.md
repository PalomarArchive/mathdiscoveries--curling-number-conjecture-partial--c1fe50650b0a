# Curling Number Conjecture: Partial Results on Seed Families, Recurrent Words and Power Bounds

Lean 4 + Mathlib formalization of partial results on the Curling Number Conjecture. The conjecture itself remains open, and this package does not prove it.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/curling-number-conjecture-partial
- **License:** Apache-2.0

## The conjecture

For a nonempty finite integer sequence `L`, the curling number `k(L)` is the largest `k` such that `L` can be written as `X Y^k` (some nonempty word `Y` repeated `k` times at the end). The curling sequence `S` of a seed `S₀` appends `k` of the current state at each step. Sloane (`arXiv:0805.2128`, Section 5) and Chaffin and Sloane (`arXiv:0912.2382`, Conjecture 1), crediting van de Bult, Gijswijt, Linderman, Sloane, and Wilks (`arXiv:math/0602498`, J. Integer Sequences 10 (2007), Article 07.1.2), state that every nonempty integer seed eventually appends curling number `1`. In `Challenge.lean` this is the parameterless proposition `CurlingNumberPartial.CurlingNumberConjecture`. It is stated and never assumed. The definitions `k` and `S` are copied verbatim from `google-deepmind/formal-conjectures`.

## Scope and theorem classification

This package proves **14 compared theorems** in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), one for each of the 14 claims listed below (see the companion archive at https://mathdiscoveries.org/results/curling-number-conjecture-partial), with **212 declarations verified** in `CurlingNumberPartial/Verify.lean`. `Solution.lean` and the `CurlingNumberPartial` library contain zero `sorry` and zero `native_decide` and use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. `Challenge.lean` holds the 14 statements with intentional `sorry` placeholders, as the Palomar Comparator format requires.

The 14 compared theorems are **not** 14 independent results (and the 212 verified declarations include helpers and sanity checks); they partition into four disjoint groups (`5 + 1 + 4 + 4 = 14`):

1. **Independent compared theorems absent from the cited prior work below and the 2026-12-10 companion literature search log (5 theorems).** (The cited prior work consists of van de Bult et al. `arXiv:math/0602498`, Sloane `arXiv:0805.2128`, Chaffin–Sloane `arXiv:0912.2382`, Chaffin et al. `arXiv:1212.6102`, and Yi Yu's three Zenodo preprints `24703427`, `24711952`, `24711964`; the dated 2026-12-10 search log covering arXiv, zbMATH, CORE, OEIS, MathOverflow/Math.SE, and Zenodo—with Semantic Scholar and OpenAlex attempted and incomplete due to HTTP 429 rate limiting—is archived with the companion page.)
   - **T3 `reaches_one_of_missing_232223_int`:** Every nonempty integer seed omitting `2,3,2,2,2,3` as a contiguous factor reaches curling number `1`. Proof outline: assuming an orbit never reaches `1`, T2 forces an arbitrarily late suffix `2,2,2,3,2,2,2,3,2` (hence an occurrence of `2,3,2,2,2,3`), while `CurlingPartialR64.M083.CurlingNumberPartial.FirstPowerFactor.initial_factor_or_hit` paired with the kernel-checked `CurlingPartialR64.M081.CurlingNumberPartial.FreshPower.first_232223_test` certificate shows that any first occurrence of `2,3,2,2,2,3` arising after the seed forces a curling number `1`, contradicting omission from the seed. This is the sole independent seed-family result; it contains, without step bounds, the reach-1 statements of `doi:10.5281/zenodo.24703427`, `doi:10.5281/zenodo.24711952`, and `doi:10.5281/zenodo.24711964`, and recovers none of their step bounds.
   - **T8 `reaches_one_of_eventual_squares_thirteen`:** Equivalent by contraposition to a constraint on any nonempty integer orbit that never reaches `1`: arbitrarily late states have no terminal square of nonempty root length at most `13`. Written as an implication in Lean so finite pre-1 orbit witnesses apply; for any orbit that reaches `1`, the `(∀ i ≤ t, k (S L i) ≠ 1)` guard activates only on the finite prefix before the first `1`, so the premise holds automatically for every `B` past that stage.
   - **T9 `reaches_one_of_bounded_exact_three_periods`:** Equivalent by contraposition to a constraint on any nonempty integer orbit that never reaches `1`: for every `P`, arbitrarily late curling-number-3 states have every terminal cube root of length strictly greater than `P`. Written as an implication in Lean; for any orbit that reaches `1`, the `(∀ t < n, k (S L t) ≠ 1)` guard activates only on the finite prefix up to the first `1`, so the premise holds automatically for every `N` past that stage.
   - **T13 `reaches_one_from_record_root`:** At a first terminal cube `Y^3` of minimal period `p > B ≥ L.length` with curling number `3`, if `S (Y^3) t` has curling number `1` with `t + 6B ≤ 3p + 2`, then `S L (m + t)` has curling number `1`.
   - **T14 `reaches_one_after_cube_record_iff`:** At such a record cube with `p ≤ m`, curling number `3` now and `2` one period earlier, `S L (m + 1)` has curling number `1` if and only if its last `2p` entries have curling number `1`.

2. **Conditional recurrence engine — vacuous if the conjecture holds (1 theorem).**
   - **T2 `recurrent_222322232`:** Engine of T3; in any nonempty integer orbit that never reaches `1`, `2,2,2,3,2,2,2,3,2` is a suffix of arbitrarily late states. Its hypothesis is satisfiable if and only if `¬ CurlingNumberConjecture` (`recurrent_222322232_cond`).

3. **Internal corollaries inside this deposit — not double-counted as independent (4 theorems).**
   - **T1 `recurrent_2223222`:** Corollary of T2 at bound `B + 2` (likewise vacuous if the conjecture holds; `recurrent_2223222_cond`).
   - **T4 `reaches_one_of_missing_32223`:** Logically implied by T3 (`3,2,2,2,3` is a factor of `2,3,2,2,2,3`, making the `{2, 3}` entry hypothesis redundant in that alternative deduction from T3); the shipped Lean proof (`CurlingNumberPartial/Bank/ReachesOneOfMissing32223.lean`) uses the `{2, 3}` hypothesis directly to constrain curling outputs to `{2, 3}` and transfer `3,2,2,2,3` back to the seed via `factor_in_binary_seed`.
   - **T5 `reaches_one_of_missing_three_twos_then_three`:** Corollary of T3 (`2,2,2,3` is a factor of `2,3,2,2,2,3`).
   - **T6 `reaches_one_of_no_adjacent_two_three`:** Corollary of T3 (`2,3` is a factor of `2,3,2,2,2,3`).

4. **Derivable from `arXiv:math/0602498` — not claimed as new (4 theorems).**
   Not printed there for arbitrary seeds, so explicitly labeled derivable and not claimed as new:
   - **T7 `curling_number_conjecture_of_no_consecutive_large_values`:** Derivable from `arXiv:math/0602498` §5.1 plus the append bound; also a corollary of T6.
   - **T10 `fourth_power_root_le_eighty_five`:** Derivable from `arXiv:math/0602498` §4.6 (first `5` of `A^(3)` at position `343`, giving `4|Y| ≤ 341` and `|Y| ≤ 85`) and §3. Proved with no restriction on `W.length`.
   - **T11 `binary_run_has_crossing_cube`:** Derivable from `arXiv:math/0602498` §4.6 (first `4` of `A^(2)` at position `42`).
   - **T12 `high_excursions_agree`:** Derivable from `arXiv:math/0602498` §3 by adapting the proof of Lemma 3 and Theorem 4 (printed there for glue prefixes); a related first-disagreement argument in Theorem 23 of `arXiv:1212.6102` assumes the conjecture, while T12 does not. Proved with no restriction on `A.length` or `B.length`.

`formalization.yaml` gives the plain-language reading and classification of all 14 statements.

### Non-vacuity

Twelve of the 14 theorems (T3–T14) have a concrete, non-degenerate witness in `CurlingNumberPartial/Sanity.lean` verified purely in the Lean kernel (zero `native_decide`): T3–T7 use seeds with `k(L) ≥ 2` and tail lengths `1`–`7` (`[3,2,2,2,3,2,2,2]`, `[2,2,2,3,2,2,3]`, `[2,2,3,2,2,3]`, `[3,3,2,2,5,5]`, `[2,4,4,2,4,4,6,6]`); T8 (`B = 0`) and T9 (`N = 0, P = 4`) use `[2,2,2,3,2,2]` (tail `8`, curling numbers `2,3,2,2,2,3,3,2,1`, exercising `5` stages with `k = 2` and `3` stages with `k = 3` before the first `1`, subject to the finite-prefix caveat noted above; this length-6 seed and its 14-term, 8-append pre-1 orbit were already documented in Table 10 of `arXiv:math/0602498` and Section 5 of Sloane `arXiv:0805.2128`, so the contribution here on that example is the formal verification of the two guarded premises for T8 and T9, not the orbit itself); T10 uses `W = [3,3,2,3,3,2,3,3]`, `Y = [3] ≠ []`, `n = 0`, `m = 5` (exercising `W.length = 8 > n + 1 = 1`); T11 uses `[2,2,3,2,2,2,3,2]`; T12 uses `A = [1]`, `B = [5,4,3,2,1]` (`A ≠ B`), `n = m = 3`, `a = 2`, `t = 4` (exercising `B.length = 5 > m + 1 = 4`); `T13` uses `[1]` at stage `44` (`p = 4, B = 1, t = 2`) and `T14` uses `[1]` at stage `44` (`p = 4, B = 1`). For T14 both sides of the equivalence are false on that witness (`k(S [1] 45) = 2`); no instance with both sides true is exhibited. T2 and T1 carry Lean receipts `recurrent_222322232_cond` and `recurrent_2223222_cond` proving that their hypotheses are satisfiable if and only if `¬ CurlingNumberConjecture`.

### Left out

The source formalization proved six further results that are not in the compared set: one with hypotheses that cannot hold together, four whose hypotheses describe a whole infinite orbit with no certificate that they can be met, and one phrased through fuel-bounded search predicates. `CurlingNumberPartial/BARRIERS.md` lists each one with its reason.

## Build and Check

```bash
lake exe cache get
lake build
lake env lean CurlingNumberPartial/Verify.lean
lake env lean CurlingNumberPartial/Sanity.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

The first four commands run from this `lean/` directory with only the pinned Mathlib dependency. The last command needs the external Palomar `comparator` Lake tool for `leanprover/lean4:v4.35.0`, which `lakefile.toml` does not declare; where it is installed it compares `Challenge.lean` against `Solution.lean` for the 14 theorem names in `comparator.json` (`definition_names` is empty; permitted axioms `propext`, `Classical.choice`, `Quot.sound`). No independent Palomar Comparator replay has been run for this package (see Provenance and Review Status).

`CurlingNumberPartial/Verify.lean` prints the axioms of the 212 explicitly listed public library and `Sanity` theorems (`212` `#print axioms` queries), and `CurlingNumberPartial/Sanity.lean` replays all 12 non-vacuity witnesses, 2 conditional-equivalence receipts, and 10 definition tests (24 public theorems total, plus 14 private helper lemmas). `CurlingNumberPartial/receipt.json` records the Lean 4 kernel check (`status: PASS`, `kernel_bound: true`, `allow_native_decide: false`), verifying `Verify.lean`'s 212 declarations (`declarations_verified: 212`, `axioms_stdout_sha256`), `Sanity.lean`'s 24 public theorems (`12` non-vacuity witnesses, `5` positive tests, `5` negative tests, plus the `2` conditional-equivalence receipts), 23 local `kernel_audit` specification type checks against `Challenge.lean` (`0` mismatches), and `kernel_fidelity` (`ok: true`, `spec_module: Challenge`); it records no `Solution.lean` vs. `Challenge.lean` Palomar Comparator replay. Independent Palomar Comparator replay runs `comparator.json` against `Challenge.lean` and `Solution.lean` via the pinned Palomar submission workflow (`PalomarRegistry/PalomarSubmission`).

## Prior Work and Antecedents

Read status matches `formalization.yaml`:

- **F. J. van de Bult, D. C. Gijswijt, J. P. Linderman, N. J. A. Sloane, and A. R. Wilks**, *"A slow-growing sequence defined by an unusual recurrence"*, J. Integer Sequences 10 (2007), Article 07.1.2, `arXiv:math/0602498` (v1, 22 Feb 2006). Read in full (arXiv v1 text extraction). Introduces the curling number and higher-order sequences `A^(m)`, proves Lemma 3, Theorem 4 (on glue prefixes), Theorem 5 (`A^(m) = B^(m)`), and unboundedness (Corollary 6), records in Section 4.6 that `4` first appears in `A^(2)` at position `42` and `5` in `A^(3)` at position `343`, states in Section 5.1 the Finiteness Conjecture (together with the remark that any value absent from the starting string is immediately followed by `1`), and lists in Table 10 the length-6 `{2, 3}` starting string `2,2,2,3,2,2` producing length 14 (eight appends before the first `1`). Source from which T7, T10, T11, and T12 can be derived.
- **N. J. A. Sloane**, *"Eight Hateful Sequences"*, `arXiv:0805.2128` (v1, 14 May 2008). Section 5 (*The Curling Number Conjecture*) and front matter read from the arXiv v1 PDF text extraction; the other seven sections were not read. Earlier printed statement of the general Curling Number Conjecture for any finite string over any alphabet, and worked length-6 `{2, 3}` seed `2,2,2,3,2,2` extending for 14 terms (eight appends before the first `1`, matching Table 10 of `arXiv:math/0602498`); the `CurlingNumberPartial/Sanity.lean` contribution on `[2,2,2,3,2,2]` is the formal check of the two guarded premises for T8 and T9, not the orbit itself.
- **B. Chaffin and N. J. A. Sloane**, *"The curling number conjecture"*, `arXiv:0912.2382` (v5, 18 Feb 2013). Read in full (arXiv v5 text extraction). States the conjecture as Conjecture 1, crediting van de Bult et al. (2007), and reports computations and conjectures for seeds of `2`s and `3`s. The conjecture remains open there.
- **B. Chaffin, J. P. Linderman, N. J. A. Sloane, and A. R. Wilks**, *"On curling numbers of integer sequences"*, J. Integer Sequences 16 (2013), Article 13.4.3, `arXiv:1212.6102` (v3, 12 Mar 2013). Read in full (arXiv v3 text extraction). Reports computations of the longest tail `Ω(n)` for `{2, 3}` seeds (`n ≤ 48`, conjecturally to `80`), proves Theorem 7 (prefixing increases curling number by at most `1`) and recurrences for `c(n, k)` (Theorems 8, 20), proves Theorem 23 (assuming the conjecture, a `1`-free seed continues as Gijswijt's sequence after its first `1`), and states in Section 6 that the conjecture remains open even for `{2, 3}` seeds.
- **Yi Yu**, *"The Curling Number Conjecture (Chaffin--Sloane; OEIS A094004) for Seeds with at Most One Adjacent Pair 22: Termination within N/2+18 Steps"* (Zenodo preprint, 2026-11-30, `doi:10.5281/zenodo.24703427`, version record `doi:10.5281/zenodo.24703428`). Read in full from TeX source. Written proof produced with AI assistance, not formalized in Lean; gives step bound `⌊N/2⌋ + 18` for seeds of length `N` with at most one `22` (overlaps counted) and each integer `b ≥ 4` occurring at most once.
- **Yi Yu**, *"The Curling Number Conjecture (arXiv:0912.2382): A Logarithmic Termination Bound for Seeds with at Most One 22"* (Zenodo preprint, 2026-12-01, `doi:10.5281/zenodo.24711952`, version record `doi:10.5281/zenodo.24711953`). Read in full from TeX source. Written proof produced with AI assistance, not formalized in Lean; gives step bound `< 145 + 70 log_{3/2}(N + 1)` for seeds of length `N` with at most one `22` (overlaps counted), at most one `4`, and each `b ≥ 5` occurring at most `b - 2` times, and re-proves `⌊N/2⌋ + 18`.
- **Yi Yu**, *"The Curling Number Conjecture (arXiv:0912.2382): A Uniform Bound Under an Arithmetic-Progression Condition"* (Zenodo preprint, 2026-12-01, `doi:10.5281/zenodo.24711964`, concept DOI `doi:10.5281/zenodo.24711963`). Read in full from TeX source. Written proof produced with AI assistance, not formalized in Lean; gives uniform step bound `min{⌊N/2⌋ + 18, 78}` appends for seeds of length `N` with no `222` satisfying an arithmetic-progression exclusion on the end positions of `22` and the positions of each integer `b ≥ 4`.
- **google-deepmind/formal-conjectures**, `FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean`. Lean 4 statement of the conjecture; the definitions `k` and `S` here are copied verbatim from it.

Every seed satisfying any of Yi Yu's three Zenodo notes (`24703427`, `24711952`, `24711964`) contains no `2,2,2` and hence no `2,3,2,2,2,3`, so its reach-1 statement is contained in `reaches_one_of_missing_232223_int` (T3, and in its corollary T5). This package recovers **none** of the three Zenodo notes' step bounds.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. The package has not been submitted to the Palomar Registry, and no independent Palomar Comparator replay has been run.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
