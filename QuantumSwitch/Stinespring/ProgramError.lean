import QuantumSwitch.Stinespring.Readout
import QuantumSwitch.Stinespring.JointTest
import QuantumSwitch.Channels.Hybrid
import QuantumSwitch.Channels.TraceAverage

/-!
# Joint error for two privately stored program halves

The entire input program is an average of products at fixed hidden
parameters. The intervening channel can use the complete output of the
first retrieval. Its action is unrestricted. The hidden parameters are
averaged inside the distance, and the proof applies to every reference.

This proves the two-use estimate in arXiv:2611.10615v5 S3 and its
extension to arbitrary interventions in S4.
-/

namespace QuantumSwitch.Program

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E H R P S Θ : Type}
  [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [MeasurableSpace Θ] {A : Channel T T}

/-- At a fixed value of the hidden parameters, each use contributes at most δ. -/
theorem readout_error (retrieve : Channel (T × H) (T × E))
    (M : Channel ((T × E) × R) (T × P)) (ρ : State ((T × R) × S))
    (v : Dilation A E) (σ : State H) {δ : ℝ}
    (h : CompleteBound (decode retrieve σ) (Channel.ofReferenceIsometry v.iso) δ) :
    traceNorm (readout retrieve M ρ (σ.prod σ).matrix -
      (DilationLaw.idealOutput M ρ v).matrix) ≤ 2 * (δ + δ) := by
  rw [readout_product]
  have hdist := h.repeated M S ρ
  change (1/2 : ℝ) * traceNorm
    ((((((decode retrieve σ).prod (Channel.idChannel P)).comp
      (M.comp ((decode retrieve σ).prod (Channel.idChannel R)))).prod
        (Channel.idChannel S)).applyState ρ).matrix -
          (DilationLaw.idealOutput M ρ v).matrix) ≤ δ + δ at hdist
  linarith

/-- A two-level mixture with a common hidden dilation and a private random
parameter, for example the phase in the conditional isometry. -/
def pairMatrix (σ : Dilation A E → Θ → State H) (v : Dilation A E) (θ : Θ) : CMatrix (H × H) :=
  ((σ v θ).prod (σ v θ)).matrix

/-- Uniform one-use guarantees yield a joint guarantee after averaging a
product ensemble. Both integrability hypotheses concern only the prepared
program, so they can be proved before choosing the tester. -/
theorem jointError_of_program (μ : DilationLaw A E) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (p : Channel Unit (H × H)) (retrieve : Channel (T × H) (T × E))
    (σ : Dilation A E → Θ → State H) {δ : ℝ}
    (hθ : ∀ v, Integrable (pairMatrix σ v) ν)
    (hv : Integrable (fun v => ∫ θ, pairMatrix σ v θ ∂ν) μ.measure)
    (hp : p.map 1 = ∫ v, ∫ θ, pairMatrix σ v θ ∂ν ∂μ.measure)
    (h : ∀ v θ, CompleteBound (decode retrieve (σ v θ)) (Channel.ofReferenceIsometry v.iso) δ)
    (M : Channel ((T × E) × R) (T × P)) :
    JointErrorAt μ M (joint p retrieve M) (δ + δ) := by
  intro S _ _ ρ
  have hi (v : Dilation A E) :
      traceNorm (readout retrieve M ρ (∫ θ, pairMatrix σ v θ ∂ν) -
        (DilationLaw.idealOutput M ρ v).matrix) ≤ 2 * (δ + δ) :=
    traceNorm_processed_const_le _ _ (hθ v)
      (fun θ => readout_error retrieve M ρ v (σ v θ) (h v θ))
  have hm := traceNorm_processed_mean_le (readout retrieve M ρ) hv
    (μ.idealOutput_integrable M ρ) hi
  rw [← hp, readout_apply, ← DilationLaw.average_matrix] at hm
  change (1/2 : ℝ) * traceNorm
    ((((joint p retrieve M).prod (Channel.idChannel S)).applyState ρ).matrix -
      (μ.average M ρ).matrix) ≤ δ + δ
  linarith

end

end QuantumSwitch.Program
