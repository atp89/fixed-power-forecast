# Verification report

29 December 2026 · Lean 4.36.0 on Linux · Paper 1

## Scope of the candidate

The registry entry is **From two Vandermonde limits to a quadratic frequency cutoff**. The source of record is [Challenge.lean](Challenge.lean). [Ray.lean](Ray.lean) is the comparison root and publicly imports the proof modules. A reader can inspect all assumptions without importing the solution.

| Paper | Declaration in PhaseGrid | Input and conclusion |
|---|---|---|
| Lemma 3 | sparseGrid | A nonsingular sample and local degree and constraint counts give a simultaneous nonvanishing grid choice. |
| Corollary 4 | triadGrid | For 4s labels with incidence at most three, a bounded integer choice preserves rank and introduces no accidental equalities or triples. |
| Lemma 4a | commonCutoff | A common identity for cleared constant terms yields one open interval of positive amplitudes for every member of a finite model family. |
| Corollary 4b | cutoffFromRay | Given entrywise convergence to the stated two blocks, Lean proves nonvanishing, derives the sample and gives a common cutoff and amplitude interval. |

The conditions in the fourth statement include degree bounds, distinct positive nodes within each group, sparsity, the cleared constant-term identity on admissible tuples and the scaled entrywise convergence. They contain actual mathematical work in the application. No definition contains a proof hole. Each of the four Challenge placeholders specifies a theorem supplied by the independent solution.

## Checks performed

* The isolated project build used the repository's source and Lake configuration with local package path overrides for the pinned upstream archives. These avoided network checkout in the build. The checked-in manifest has the original Git URLs and revisions. The [build log](verification/lake.txt) records the result. Reconstructing the exact commit from public GitHub remains a separate registry step.
* The solution development contains 45 public theorem declarations. The [axiom reports](verification/axioms.txt) cover all of them. The permitted list is propext, Classical.choice and Quot.sound. The 11 Lean modules include a separate Challenge with four deliberate placeholders. The local [preflight](verification/preflight.txt) includes upstream v0.4 metadata schema validation and declaration alignment.
* The module exports were generated locally from the pinned compiler and source with lean4export 3.1.0, using the target declarations, permitted axioms and primitive targets of the bundled Comparator. The large raw exports are omitted. See [export hashes](verification/exports.sha256). The source is sufficient to regenerate the exports.
* The [standard sandbox attempt](verification/sandbox.txt) failed before the Lean kernel could check the solution because the host denied bubblewrap a NETLINK_ROUTE socket. The generic last line is the wrapper's report of the subprocess exit.
* The [local comparison](verification/comparator.txt) used the same fresh exports with `--inadvisably-no-sandbox`. Comparator matched all four targets and its Lean default kernel accepted the solution. That run does not provide a sandbox trust guarantee.
* A separate [con-ron run](verification/con-ron.txt) with `--verified --jobs=2` accepted 18200 declarations from the same solution export. This checks the proof dependencies independently of the default Lean kernel. It does not check the match to the paper or replace the registry's isolated build.

Two preliminary comparisons of the fourth target identified a difference in implicit binder order and in compiler-generated auxiliary proofs for numeric literals. The final statement uses the same binder order and the same local recurrence definition in both modules. The solution proves that the recurrence equals the earlier one. No mathematical hypothesis was removed to accommodate the checker.

## Further checks and limits

The [exact replay](verification/replay.txt), [signed limit checks](verification/limits.txt) and [negative controls](verification/negative-controls.txt) are separate from the formal proof. The independent audit reports a diagnostic sign correction and explains why it left the tested determinants unchanged.

Lean additionally proves finite path coding estimates under explicit expansion and reconstruction assumptions, the two-channel product count and supporting identities. Those are outside the four comparison targets.

The following links in the full PDE theorem remain written proofs.

1. Derivation of the polynomial degrees, stabilization bound and constant-term identities from the Fourier tree expansion.
2. Proof of the entrywise limits from the ordered interaction coefficients. Lean takes these estimates as hypotheses and proves the rest of the matrix argument.
3. PDE regularity, the local inverse function theorem application, the Borsuk–Ulam lower bound and conversion of the finite coding estimates to the asymptotic rates.
4. The full sensor extension and the construction of the one-shell polynomial from the differential equation. The latter uses exact Python computations.

## Reproduction and submission

Follow [README.md](README.md) in a trusted clone. The normal sandboxed command is `lake comparator --config comparator.json`. To test the same export route with isolation enabled and run the second kernel, use `bash checks/verify_exports.sh`. A capable Linux host with bubblewrap is needed. The scripts do not silently disable the sandbox.

The [Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) requires its own mechanical and editorial checks. The local results do not imply registration, scientific priority, journal acceptance or human peer review.
