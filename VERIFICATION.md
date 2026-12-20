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
if [[ ! -e evidence/checks.json && ! -e evidence/replay.tsv ]]; then
  python3 scripts/receipts.py --write
fi
python3 scripts/receipts.py
python3 scripts/test_records.py --full
python3 scripts/publication.py
python3 scripts/reader.py "$(git rev-parse HEAD)" --release
git diff --exit-code
```

The last comparison reads the summary `evidence/checks.json` and the module table `evidence/replay.tsv`. A first run without either file generates both from the completed checks. When the repository includes the records, every new run must match them. To test such a checkout against the recorded source digest alone, run `python3 scripts/receipts.py --check-sources`. That faster check cannot replace a build. The generated reader starts at `.lake/reader/index.html`.

The workflow retains the raw build logs, comparison logs, replay data and static reader pages in a run artifact. Open [GitHub Actions](https://github.com/Ustcmilkquamtum/QuantumSwitch-Lean/actions/workflows/verify.yml), choose the run for the exact commit, and check its conclusion before using its logs. An unsuccessful run can contain useful partial logs.

## Read the evidence

### 1. Manuscript and coverage

[Blueprint/sources.json](Blueprint/sources.json) records the original sources. [Blueprint/targets.json](Blueprint/targets.json) links them to proofs, page numbers, related claims and focused audits. The [generated index](THEOREMS.md) includes 23 entries from the paper and 14 from the accuracy note, including the unnumbered Haar lemma. One result can need several declarations, and a declaration can contribute to several results.

To compare your own extracted [arXiv v5 archive](https://arxiv.org/src/2611.10615v5) and [Draft 2 source](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex), supply the directory containing the 19 TeX files and the separate note file. The second command takes the two original PDFs. These optional checks require the actual manuscripts. The regular CI job validates the recorded inventory and does not download the manuscripts.

```bash
python3 scripts/sources.py /path/to/flat-v5 /path/to/accuracy-note.tex --show A.S3.2
python3 scripts/targets.py --paper-pdf /path/to/paper.pdf --note-pdf /path/to/accuracy-note.pdf
```

Hashes establish source identity. The [proof reviews](Blueprint/README.md) explain how the hypotheses, physical objects, quantifiers and conclusions correspond. A reader can challenge that correspondence even after a successful build.

### 2. Elaboration and kernel dependencies

[modules.py](scripts/modules.py) builds the local import graph, checks coverage and flags proof placeholders, unapproved declarations and selected ways of bypassing ordinary elaboration. This scan complements the kernel checks.

[Verification.lean](Verification.lean) imports the mathematical libraries, public solutions and focused checks. [FullAudit](Verification/FullAudit.lean) inspects every local mathematical module in the imported environment, including the vendored Haar library. It checks the axiom list for every local constant, rejects any local axiom, and then traverses the kernel dependencies of every safe logical declaration. Missing dependencies and executable companions in that closure are fatal. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. In particular, a proof depending on `sorryAx` fails.

[TargetAudit](Verification/TargetAudit.lean) checks that each named witness is a theorem in its expected module. It follows kernel dependencies through local proof modules and records the indexed witnesses reached. The [per-result table](evidence/targets.md) shows local counts for each witness. The project-wide closure also includes imported dependencies.

Count distinct witness names when comparing the two sources. For example, [P.S3.6](evidence/targets.md#p-s3-6) and [A.S5.Haar](evidence/targets.md#a-s5-haar) both cite the same theorem, `QuantumSwitch.Haar.Dual.vector_residual_bound`. It appears in both source totals and only once in the overall count. The dependency closures of different witnesses also overlap.

### 3. Replay by Lean4Lean

[The driver](scripts/replay/Driver.lean) starts with an environment of external imports and rejects a starting environment containing any local proof module. It reads the compiled modules in dependency order. Each new group of constants goes to Lean4Lean. Identical repeated theorem declarations must agree in universe parameters, type, value and mutual block. Each logical declaration must be present in the resulting environment.

[The log validator](scripts/replay/validate.py) requires an ordered entry per module. [The reconciliation script](scripts/receipts.py) compares that set with the import graph and checks the totals against the kernel audit. The counts of declarations and constants can differ because a single declaration can introduce several constants. The logical total in the kernel audit includes repeated entries across modules. The replay counts identical repeats separately.

This step uses a second implementation of the checker. It accepts the external starting libraries as inputs. It does not independently rebuild the mathematical foundations of Mathlib or the quantum information library. Diagnostic commands and generated executable companions are outside the mathematical replay.

### 4. Comparison of public statements

The [Letter](Specifications/Letter.lean) and [note](Specifications/Note.lean) files state the public propositions without importing the bounds. [contracts.py](scripts/contracts.py) checks the correspondence of names, the pinned model source files and the two configurations. The comparison covers four statements for the Letter and eight for Draft 2. For instance, the public C1 statement concerns a common random draw used twice. The [deterministic one-use claim](Paper/Exact/SingleProvider.lean) has its own indexed proof.

Lean Comparator exports closed reference proofs and submitted proofs in separate environments. It compares the public statements and checks the submitted export with Lean's default kernel. Both configurations require explicit success from the tool. You can repeat one group with `bash scripts/comparator/run.sh letter` or `bash scripts/comparator/run.sh note`.

The reference declarations were set up during this formalization. They share the definitions and can use the same proved lemmas. This check protects the recorded mathematical contract against drift. It is neither a blind test nor a second independent solution to the research problems.

### 5. Negative controls for the reports

[test_records.py](scripts/test_records.py) first checks that the recorded dependencies, local counts and axiom sets are consistent along the transitive closure. It then checks that the validators reject modified **copies** of the data. Run `python3 scripts/test_records.py` for just the six witness checks. With `--full` it also uses the fresh replay and comparison logs.

| Input copied for a test | Changes that must be rejected |
| --- | --- |
| Theorem records | Missing witness, conflicting duplicate, wrong module, extra axiom, invalid closure size or a reference to the witness itself |
| Lean4Lean output | Missing entry, reordered entries or inconsistent total |
| Comparator logs | Missing acceptance message in either the Letter or the note |

These controls test the reporting code. They do not contribute mathematical hypotheses or proofs. The original records stay unchanged.

## Updating the records

The commands above compare generated results to the committed records. When deliberately changing a proof, regenerate entry points and target checks only after reviewing the import and statement changes. Use `scripts/report.py --write --log .lake/reports/verification.log` after a successful kernel audit, then `scripts/receipts.py --write` after a complete replay and both comparisons. Review the differences and run the read-only checks again. Never regenerate model fingerprints to silence a failed comparison.
