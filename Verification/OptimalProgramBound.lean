import Accuracy.Optimal.Program.Actual
import Verification.Audit

/-! # Simultaneous program estimates for general and physical prefixes -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Moments Optimal.Shared Gaussian
open Optimal.Program Optimal.Precision Transcript World PhysicalPlan
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768

/- The threshold u is chosen after the common measurement. -/
example {k R n : ℕ} [NeZero k] {ρ : ℝ} {J : Type} [Fintype J]
    (D : J → Bank k 0) (f : (z : J) → CMatrix (Data k) → (D z).bundle R → ℂ)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (hr : k ≤ R)
    (hm : n ≤ k*R) (h : Generated D f ρ n) :
    ∃ p : J → Sample k → ℝ,
      Joint (X := fun z => (D z).bundle R) f p ∧
      (∀ z, (∀ x, 0 ≤ p z x) ∧
        Integrable (p z) (standard (Data k × Data k)) ∧
        (∫ x, p z x ∂standard (Data k × Data k)) =
          ∫ U : Basis k, weight (f z U.val) ∂unitaryHaarMeasure) ∧
      ∀ u : ℝ, 1 ≤ u → Good R (rate ρ) u (retired D) p :=
  program_bound D f hp hl hr hm h

open Precision.Program in
example {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Precision.Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (b : Trial K)
    (s : Fin q) (e : Bit) :
    ∃ p : IndexAt S C a s → Moments.Sample k → ℝ,
      Joint (X := fun _ => Register.dim k) (witness S C a F b s e) p ∧
      ∀ u : ℝ, 1 ≤ u →
        Good R (1/13) u (fun z g => (raw S C a s z.2.2.2 g).D) p :=
  actual_bound S C a F b s e

run_cmd do
  for n in [``Optimal.Program.actual_bound, ``Optimal.Program.averaged_tilt,
    ``Optimal.Program.copied_le, ``Optimal.Program.invalid, ``Optimal.Program.used_positive,
    ``Optimal.Program.used_trace, ``Optimal.Program.used_upper, ``Optimal.Program.halves,
    ``Optimal.Program.eligible_le, ``Optimal.Program.from_score,
    ``Optimal.Program.event_measurable, ``Optimal.Program.event_weight, ``Optimal.Program.later,
    ``Optimal.Program.excess_here, ``Optimal.Program.next_free, ``Optimal.Program.copied_free,
    ``Optimal.Program.eligible_free, ``Optimal.Program.detect, ``Optimal.Program.Reach.paid,
    ``Optimal.Program.pointwise, ``Optimal.Program.observe, ``Optimal.Program.Observation.pos,
    ``Optimal.Program.Observation.normalization, ``Optimal.Program.Observation.score,
    ``Optimal.Program.actual_at, ``Optimal.Program.actual_off, ``Optimal.Program.actual_le,
    ``Optimal.Program.lift_inc, ``Optimal.Program.thresholds, ``Optimal.Program.program_bound,
    ``Optimal.Program.simultaneous, ``Optimal.Program.Step.guard, ``Optimal.Program.Reach.guard,
    ``Optimal.Program.Step.local_bound, ``Optimal.Program.scalar_form,
    ``Optimal.Program.match_rate, ``Optimal.Program.rays_in_block, ``Optimal.Program.blocks_all,
    ``Optimal.Program.gram, ``Optimal.Program.Joint.observation,
    ``Optimal.Program.joint_observe] do
    Verification.checkTheorem n
