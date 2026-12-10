# `CurlingNumberPartial`: Lean 4 Partial Results on the Curling Number Conjecture

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) library for `curling-number-conjecture-partial` (`https://mathdiscoveries.org/results/curling-number-conjecture-partial`), packaged for Palomar Comparator verification (`Challenge.lean`, `Solution.lean`, `comparator.json`, `14` compared theorems, one per claim, `212` declarations explicitly listed in `Verify.lean`). Relative to the cited prior work (`arXiv:math/0602498`, `arXiv:0805.2128`, `arXiv:0912.2382`, `arXiv:1212.6102`, and Zenodo `24703427`, `24711952`, `24711964`) and the dated 2026-12-10 companion literature search log archived with the companion page, the 14 compared theorems consist of 5 independent theorems absent from those sources (`T3, T8, T9, T13, T14`), 1 conditional recurrence engine vacuous if the conjecture holds (`T2`), 4 internal corollaries (`T1, T4, T5, T6`), and 4 theorems derivable from `arXiv:math/0602498` and not claimed as new (`T7, T10, T11, T12`). The Curling Number Conjecture (Chaffin and Sloane, `arXiv:0912.2382`, Conjecture 1) remains open; `CurlingNumberConjecture` is stated in `Defs.lean` and never assumed.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Layout

- `Defs.lean`: the curling number `k`, the curling sequence `S`, `promotedWord`, and `CurlingNumberConjecture`, matching `Challenge.lean`.
- `Vocab.lean`, `Bridge.lean`, `Orbit.lean`: shared vocabulary (including `word` and `IsPow`) and the bridges from the source chains to the `Defs` statements.
- `R64/`, `R69/`, `Bank/`: the proof chains of the source formalization.
- `Main.lean`: the 14 compared theorems (including unconditional excursion-separation proofs holding for arbitrary seed lengths in `fourth_power_root_le_eighty_five` and `high_excursions_agree`).
- `Sanity.lean`: definition tests, 12 concrete non-degenerate non-vacuity witnesses (`T3`–`T14`), and the two receipts `recurrent_2223222_cond` and `recurrent_222322232_cond`, which prove that the hypotheses of `T1` and `T2` are satisfiable if and only if `¬ CurlingNumberConjecture`.
- `Verify.lean`: 212 `#print axioms` queries explicitly listing the public library and `Sanity` theorems.
- `BARRIERS.md`: theorem classification summary, results of the source formalization left out of the compared set with reasons, and non-claims.
- `fidelity.json`: automated statement-fidelity assessment ledger mapping the 14 compared theorems, definitions, witnesses, and conditional receipts against the informal claims (model identifiers are omitted in public reader copies; its disclosure of `static_pre_seal` with `kernel_fidelity: null` refers to the earlier historical pre-seal receipt supplied at assessment time).
- `receipt.json`, `axioms.out`: post-seal cloud kernel check record (`mode: comment_only_certified` over `full_kernel_build`, `kernel_bound: true`: verifies 212 `Verify.lean` `#print axioms` queries, 38 `Sanity.lean` theorems, 23 local `kernel_audit` specification type checks against `Challenge.lean`, and `kernel_fidelity.ok = true`; records no `Solution.lean` Palomar Comparator replay; supersedes the historical pre-seal receipt noted in `fidelity.json`).
