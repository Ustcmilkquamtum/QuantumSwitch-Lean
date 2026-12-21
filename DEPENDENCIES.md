# Dependencies and trust boundary

The [main manifest](lake-manifest.json) and [replay manifest](scripts/replay/lake-manifest.json) give the full package graphs. Both use [Lean 4.34.0](lean-toolchain), commit [293d5d0](https://github.com/leanprover/lean4/tree/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b). The Linux toolchain archives used in CI are fixed by [their SHA-256 checksums](scripts/ci/toolchain.sh).

## Mathematical inputs

| Library | Revision | Scope |
| --- | --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435) | `5ed2965` | Linear algebra, analysis, measure theory, finite combinatorics and tactics |
| [Lean-QIT](https://github.com/QuAIR/Lean-QIT/tree/8a931d4bda61ba503cfc0728704cfef5dedf2cff) | `8a931d4` | Channels, states, trace norms, Stinespring dilations and tensor operations |
| [lean-haar](https://github.com/teng10/lean-haar/tree/85b74565d636281afe1d2548ac0a82cb1c6333a9) | `85b7456` | Vendored dependency closure of `LeanHaar.SchurWeyl` and `LeanHaar.Haar` |

The [vendored sources](vendor/lean-haar/README.md) retain their copyright notices and [Apache 2.0 license](vendor/lean-haar/LICENSE). They build with this project's Lean and Mathlib versions and are included in both the axiom audit and the Lean4Lean replay.

The development proves the representation and query bounds it needs in Lean. For instance, the commutant result from lean-haar supplies a span by permutations. The project then develops the [Young-diagram calculations](QuantumSwitch/Young), [Haar estimates](QuantumSwitch/Haar) and [circuit constructions](Paper/Upper). A citation to an external theorem never acts as a Lean axiom. See [the proof map](Blueprint/README.md) for the uses of the [paper](https://arxiv.org/abs/2611.10615v5) and [the original fixed-error argument](https://ustcmilkquamtum.github.io/dilation-catalogue/optimality/).

## Verification tools

| Tool | Revision | Purpose |
| --- | --- | --- |
| [Lean4Lean](https://github.com/digama0/lean4lean/tree/d51e8adaabaaed19d838adbece49757d2a770b3c) | `d51e8ad` | A second checker for the local mathematical modules |
| [Lean Comparator](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b) | `d03acab` | Comparison of 16 public propositions and kernel checking of the solutions |
| [Lean4Export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) | `076e8e5` | Export of statements and proof dependencies |
| [Landrun](https://github.com/Zouuup/landrun/tree/573aa723afb16bb1da2dbe24fc00df46cd0ad13b) | `573aa72` | Linux process restrictions requested by Comparator |

[bootstrap.py](scripts/bootstrap.py) checks the remote URL, the checked-out commit and the tracked source files of each Lake dependency. The [tool preparation script](scripts/comparator/prepare.sh) checks the comparison tools' revisions and toolchains. The workflow builds the project from source and accepts the selected upstream Mathlib binary cache. Lean4Lean begins with the external imports. The kernel audit traverses external declarations used by local proofs when checking axioms.

Use a trusted checkout or a disposable build environment. The proof tests address mathematical correctness. They do not certify isolation of the host system, which depends on the local kernel and available process restrictions.

## Interpreting a passing run

The formal mathematics has no dependency on the verification commands, the reports or the website. Diagnostic Lean code reads the imported kernel environment. Python validates the import graph, source map and log consistency. The reader is generated from those records. A report or green workflow badge is a convenient way to inspect a run. Reproducing the checks at the linked revision provides stronger evidence. See [VERIFICATION.md](VERIFICATION.md) for the commands and accounting conventions.
