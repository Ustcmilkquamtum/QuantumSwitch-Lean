# Reproducing the verification

Start from a fresh checkout of the revision you want to test. The [workflow](.github/workflows/verify.yml) is the executable reference for Linux. Use a trusted checkout on Linux x86-64 with Git, Bash, Python 3.10 or later, the toolchain in [lean-toolchain](lean-toolchain), and Go. [The runner setup](scripts/ci/toolchain.sh) specifies the exact Linux archives and checksums. GitHub-hosted runs install those archives under their temporary directory.

## Run the checks

Run this block in Bash at the repository root. The commands stop at the first failure, including failures before `tee` in a pipeline. Keep the checkout free of previous project build products. The bootstrap step downloads source dependencies at pinned commits and the selected Mathlib cache. It never downloads compiled results from this repository.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1
mkdir -p .lake/reports
lean --version
lake --version
python3 scripts/modules.py --tracked
python3 scripts/contracts.py --tracked
python3 scripts/targets.py
python3 scripts/report.py
python3 scripts/receipts.py --check-sources
python3 scripts/publication.py
python3 scripts/test_reader.py
python3 scripts/bootstrap.py --fetch --cache

lake --no-cache build Paper 2>&1 | tee .lake/reports/paper.log
lake --no-cache build Accuracy 2>&1 | tee .lake/reports/accuracy.log
lake --no-cache build Verification 2>&1 | tee .lake/reports/verification.log
python3 scripts/targets.py --log .lake/reports/verification.log
python3 scripts/report.py --log .lake/reports/verification.log
python3 scripts/bootstrap.py

bash scripts/replay/run.sh
bash scripts/comparator/prepare.sh
bash scripts/comparator/run.sh
python3 scripts/receipts.py
python3 scripts/receipts.py --check-sources
python3 scripts/test_records.py --full
python3 scripts/publication.py
python3 scripts/reader.py "$(git rev-parse HEAD)" --release
git diff --exit-code
```

The first checks match the source digest, result inventory and saved tables. The final checks use fresh logs and compare the regenerated data with the committed [summary](evidence/checks.json), [named checks](evidence/audits.tsv), [module table](evidence/replay.tsv) and [theorem records](evidence/targets.json). No step of this sequence rewrites the expected results. For an offline consistency check run `python3 scripts/receipts.py --check-sources`. Reproducing the proofs requires the full build. The generated reader starts at `.lake/reader/index.html`.

The workflow retains the raw build logs, comparison logs, replay data and static reader pages in a run artifact. Open [GitHub Actions](https://github.com/Ustcmilkquamtum/QuantumSwitch-Lean/actions/workflows/verify.yml), choose the run for the exact commit, and check its conclusion before using its logs. An unsuccessful run can contain useful partial logs.

To compare a successful run’s downloaded artifact against an exact checkout without rebuilding, point the scripts to the extracted `reports` and `replay` folders. These commands validate saved outputs. For independent proof checking, repeat the build above.

```bash
python3 scripts/receipts.py --reports /path/to/reports --replay /path/to/replay
python3 scripts/test_records.py --full --reports /path/to/reports --replay /path/to/replay
```

## Read the evidence

### 1. Manuscript and coverage

[Blueprint/sources.json](Blueprint/sources.json) records the original sources. [Blueprint/targets.json](Blueprint/targets.json) links them to proofs, page numbers, related claims and focused audits. The [generated index](THEOREMS.md) includes 23 entries from the paper and 24 from the accuracy note, including the unnumbered Haar lemma. One result can need several declarations, and a declaration can contribute to several results.

To compare your own extracted [arXiv v5 archive](https://arxiv.org/src/2611.10615v5) and [Draft 3 source](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex), supply the directory containing the 19 TeX files and the separate note file. The second command takes the two original PDFs. These optional checks require the actual manuscripts. The regular CI job validates the recorded inventory and does not download the manuscripts.

```bash
python3 scripts/sources.py /path/to/flat-v5 /path/to/accuracy-note.tex --show A.S5.5
python3 scripts/targets.py --paper-pdf /path/to/paper.pdf --note-pdf /path/to/accuracy-note.pdf
```

Hashes establish source identity. The [proof reviews](Blueprint/README.md) explain how the hypotheses, physical objects, quantifiers and conclusions correspond. A reader can challenge that correspondence even after a successful build.

### 2. Elaboration and kernel dependencies

[modules.py](scripts/modules.py) builds the local import graph, checks coverage and flags proof placeholders, unapproved declarations and selected ways of bypassing ordinary elaboration. This scan complements the kernel checks.

[Verification.lean](Verification.lean) imports the mathematical libraries, public solutions and focused checks. [FullAudit](Verification/FullAudit.lean) inspects every local mathematical module in the imported environment, including the vendored Haar library. It checks the axiom list for every local constant, rejects any local axiom, and then traverses the kernel dependencies of every safe logical declaration. Missing dependencies and executable companions in that closure are fatal. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. In particular, a proof depending on `sorryAx` fails.

The audit also compares repeated theorem declarations directly in the imported module data. A repeated name must have the same universe parameters, type, proof term and mutual declaration list. This matters when two files ask Lean to generate equations for the same recursive function. The [replay history](CORRECTIONS.md) explains how the project now generates the two affected equations in a common dependency.

[TargetAudit](Verification/TargetAudit.lean) checks that each named witness is a theorem in its expected module. It follows kernel dependencies through local proof modules and records the indexed witnesses reached. The [per-result table](evidence/targets.md) shows local counts for each witness. The project-wide closure also includes imported dependencies.

Count distinct witness names when comparing the two sources. For example, [P.S3.6](evidence/targets.md#p-s3-6) and [A.S5.Haar](evidence/targets.md#a-s5-haar) both cite the same theorem, `QuantumSwitch.Haar.Dual.vector_residual_bound`. It appears in both source totals and only once in the overall count. The dependency closures of different witnesses also overlap.

#### Named checks for individual results

For each result the [index](THEOREMS.md) links the relevant files in `Verification/`. Their examples state concrete propositions, so a change to hypotheses or quantifiers can cause elaboration to fail. In addition, [`checkTheorem`](Verification/Audit.lean) looks up named declarations, requires them to be theorems and checks their transitive axioms.

The [table of named checks](evidence/audits.tsv) has one row per **file and theorem**. The [reader](scripts/reader.py) shows the count for each linked file. A file may cover several results, and the same theorem can occur in several files. The totals include the 140 checks in `TargetMap` and the 16 in `Specifications`. Example terms and additional checks, such as the type comparison below, are separate from these counts.

For [P.S3.4](Verification/PaperSharp.lean), the test keeps the rank fraction and the noise level independent while dimension tends to infinity. The upper and lower estimates for the interference statistic are checked before the final quadratic bound. See [the order of limits](Blueprint/ReviewPaperLower.md).

For A.S2.1, [ScorePhysical](Verification/ScorePhysical.lean) compares the actual kernel types of the two physical lower bounds. It checks that the new proof reaches its integration and pointwise spectral estimates. A dependency on the earlier physical, cut or homogeneous-history lower bound fails this test. Both routes use shared lemmas for the experiment and for the final scalar inequalities.

### 3. Replay by Lean4Lean

[The driver](scripts/replay/Driver.lean) starts with an environment of external imports and rejects a starting environment containing any local proof module. It reads the compiled modules in dependency order. Each new group of constants goes to Lean4Lean. Identical repeated theorem declarations must agree in universe parameters, type, value and mutual block. Each logical declaration must be present in the resulting environment.

[The log validator](scripts/replay/validate.py) requires an ordered entry per module. [The reconciliation script](scripts/receipts.py) compares that set with the import graph and checks the totals against the kernel audit. The counts of declarations and constants can differ because a single declaration can introduce several constants. The logical total in the kernel audit includes repeated entries across modules. The replay counts identical repeats separately. The two checkers must agree on the number of repeated declarations. The kernel audit counts repeated occurrences in project files and distinct names that also occur in the external environment. The latter count is per name because the external environment is already loaded when replay starts.

The replay matches 266 repeated declarations. Of these, 265 occur within the project. The [verification summary](evidence/checks.json) lists each name shared with a library and both of its source modules under `libraryMatches`. For example, the proof of `QIT.ReferenceIsometry.mk.congr_simp` in [ArmPair](Accuracy/TwoSidedCorrection/ArmPair.lean) also occurs in `QIT.Channels.Diamond` and `QIT.States.Purification.Uhlmann`. Both matches contribute one shared name in total.

Lean4Lean [prints a diagnostic](https://github.com/digama0/lean4lean/blob/d51e8adaabaaed19d838adbece49757d2a770b3c/Lean4Lean/Replay.lean#L137-L148) for a declaration taking more than one second. The raw log preserves it. The validator requires an ordinary `OK` record for every module in order, checks the format of these timing lines, and rejects a total for slow declarations that exceeds the elapsed time of their containing module. Unknown messages fail the check.

This step uses a second implementation of the checker. It accepts the external starting libraries as inputs. It does not independently rebuild the mathematical foundations of Mathlib or the quantum information library. Diagnostic commands and generated executable companions are outside the mathematical replay.

### 4. Comparison of public statements

The [Letter](Specifications/Letter.lean) and [note](Specifications/Note.lean) files state the public propositions without importing the bounds. [contracts.py](scripts/contracts.py) checks the correspondence of names, the pinned model source files and the two configurations. The comparison covers four statements for the Letter and twelve for Draft 3. The earlier eight statements in the note are preserved. Four new statements fix the circuit lower bound, the optimal switch rate, the ratio at each dimension and the combined separation. For instance, the public C1 statement concerns a common random draw used twice. The [deterministic one-use claim](Paper/Exact/SingleProvider.lean) has its own indexed proof.

Lean Comparator exports closed reference proofs and submitted proofs in separate environments. It compares the public statements and checks the submitted export with Lean's default kernel. Both configurations require explicit success from the tool. You can repeat one group with `bash scripts/comparator/run.sh letter` or `bash scripts/comparator/run.sh note`.

The reference declarations were set up during this formalization. They share the definitions and can use the same proved lemmas. This check protects the recorded mathematical contract against drift. The mathematical interpretation still requires review of the shared definitions and the source text.

### 5. Negative controls for the reports

[test_records.py](scripts/test_records.py) first checks that the recorded dependencies, local counts and axiom sets are consistent along the transitive closure. It then checks that the validators reject modified **copies** of the data. Run `python3 scripts/test_records.py` for six general witness checks and twelve checks of Draft 3 proof dependencies. With `--full` it runs 30 controls using the kernel, replay and comparison logs.

| Input copied for a test | Changes that must be rejected |
| --- | --- |
| Theorem records | Missing witness, conflicting duplicate, wrong module, extra axiom, invalid closure size or a reference to the witness itself |
| Draft 3 public proofs | Removing either query range from S5.5, or one of the selected cost, dilation or ratio dependencies of S6.1 |
| Named checks | Omitted audit file, duplicate check, unexpected axiom or missing A.S2.1 type and dependency comparison |
| Lean4Lean output | Missing entry, reordered entries, inconsistent total, unknown message, spurious timing line or impossible elapsed time |
| Comparator logs | Missing acceptance message in either the Letter or the note |

The [dependency list](scripts/targets.py) identifies three transitive dependencies per new public proof. The controls remove one at a time from a copy of the kernel record. For example, a record for `uniformLower` must reach both `Moderate.estimate` and `Precision.estimate`. This documents the argument used in this edition. It does not imply that every possible proof needs those lemmas.

These controls test the reporting code. The original records and mathematical hypotheses stay unchanged.

### 6. Linking a published check

The [reader](scripts/reader.py) builds three offline pages from the saved records. A local build with `--release` includes the evidence without a success badge. For publication, add `--run` and the ID of the completed GitHub Actions run. The generator checks the local tree against the revision, then requests the public run metadata directly from GitHub. It requires a successful verification of the same commit on `main` in this repository. The published pages work without a live API connection.

[The reader tests](scripts/test_reader.py) check ten rejection cases with in-memory sample data, including an unfinished run, a failed run, a different commit and a different workflow. No sample data is used to publish pages.

## Updating the records

The commands above compare generated results to the committed records. [`audits.py`](scripts/audits.py) also checks that the named theorem lists agree with the public specifications and the per-result records. It requires a success message from the physical comparison in [A.S2.1](Verification/ScorePhysical.lean). When deliberately changing a proof, regenerate entry points and target checks only after reviewing the import and statement changes. Use `scripts/report.py --write --log .lake/reports/verification.log` after a successful kernel audit, then `scripts/receipts.py --write` after a complete replay and both comparisons. Review the differences and run the read-only checks again. Never regenerate model fingerprints to silence a failed comparison.
