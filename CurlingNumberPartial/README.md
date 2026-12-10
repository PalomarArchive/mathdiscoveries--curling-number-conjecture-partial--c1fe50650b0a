# `CurlingNumberPartial`: Lean 4 Partial Results on the Curling Number Conjecture

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) library for `curling-number-conjecture-partial` (`https://mathdiscoveries.org/results/curling-number-conjecture-partial`), packaged for Palomar Comparator verification (`Challenge.lean`, `Solution.lean`, `comparator.json`, `14` compared theorems, one per claim, `212` verified declarations in `Verify.lean`). The 14 compared theorems consist of 5 independent theorems not found in the logged searches (`T3, T8, T9, T13, T14`), 1 conditional recurrence engine vacuous if the conjecture holds (`T2`), 4 internal corollaries (`T1, T4, T5, T6`), and 4 theorems derivable from `arXiv:math/0602498` and not claimed as new (`T7, T10, T11, T12`). The Curling Number Conjecture (Chaffin and Sloane, `arXiv:0912.2382`, Conjecture 1) remains open; `CurlingNumberConjecture` is stated in `Defs.lean` and never assumed.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Layout

- `Defs.lean`: the curling number `k`, the curling sequence `S`, `promotedWord`, and `CurlingNumberConjecture`, matching `Challenge.lean`.
- `Vocab.lean`, `Bridge.lean`, `Orbit.lean`: shared vocabulary (including `word` and `IsPow`) and the bridges from the source chains to the `Defs` statements.
- `R64/`, `R69/`, `Bank/`: the proof chains of the source formalization.
- `Main.lean`: the 14 compared theorems (including unconditional excursion-separation proofs holding for arbitrary seed lengths in `fourth_power_root_le_eighty_five` and `high_excursions_agree`).
- `Sanity.lean`: definition tests, 12 concrete non-degenerate non-vacuity witnesses (`T3`–`T14`), and the two receipts `recurrent_2223222_cond` and `recurrent_222322232_cond`, which prove that the hypotheses of `T1` and `T2` are satisfiable if and only if `¬ CurlingNumberConjecture`.
- `Verify.lean`: 212 `#print axioms` queries over the public library and `Sanity` declarations.
- `BARRIERS.md`: theorem classification summary, results of the source formalization left out of the compared set with reasons, and non-claims.
- `fidelity.json`: the statement-fidelity record of the back-translation and statement-fidelity audit roles (performed by the same automated AI system, distinct from the specification author).
- `receipt.json`, `axioms.out`: the kernel check record.
