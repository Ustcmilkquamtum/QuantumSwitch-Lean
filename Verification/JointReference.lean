import QuantumSwitch.Stinespring.Reference.Canonical
import Verification.Audit

/-!
# Joint test with both memory registers and no extra reference wire

The first example spells out the channel-dependent-law test of Supplement
S4. The second spells out the unitary integral in Accuracy Note (3).
-/

open QIT MeasureTheory QuantumSwitch QuantumSwitch.JointReference
open scoped Matrix.Norms.L2Operator

example {T E : Register} {q : ℕ} (c : DilationCircuit T E q) (μ : LawFamily T E) (ε : ℝ) :
    c.Simulates μ ε ↔
      ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P))
        (ρ : State (T × R)),
        (1/2 : ℝ) * traceNorm ((c.output A R P M).map ρ.matrix -
          ∫ v, (commonUse v.iso M).map ρ.matrix ∂(μ A).measure) ≤ ε :=
  DilationCircuit.iff_operational c μ ε

example {T : Register} [Nonempty T] {q : ℕ}
    (c : DilationCircuit T (T.tensor T) q) (ε : ℝ) :
    c.Simulates (canonical T) ε ↔
      ∀ (A : Channel T T) (v : Dilation A (T × T)) (R P : Register)
        (M : Channel ((T × (T × T)) × R) (T × P)) (ρ : State (T × R)),
        (1/2 : ℝ) * traceNorm ((c.output A R P M).map ρ.matrix -
          ∫ U, (commonUse (v.rotate U).iso M).map ρ.matrix ∂unitaryHaarMeasure) ≤ ε :=
  DilationCircuit.iff_unitary_integral c ε

run_cmd do
  for n in [``augment_apply,``augment_comp,``augment_intervene,``joint_enlarge,
    ``plain_integrable,``plain_average_trivial,``error_trivial,``common_enlarge,
    ``plain_average_enlarge,``error_enlarge,``Provider.iff_operational,
    ``DilationCircuit.iff_operational,``feasible_iff_operational,``costFor_operational,
    ``D_operational,``JointReference.haar_average,``DilationCircuit.iff_unitary_integral] do
    Verification.checkTheorem n
