import Accuracy.Optimal.Program.Result
import Accuracy.Optimal.Precision.Program.Average

/-! # The same bound at the physical cut used in the large-budget proof -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


open Precision
open Precision.Transcript Precision.World Precision.PhysicalPlan
open Precision.Program

variable {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (b : Trial K)
  (s : Fin q) (e : Bit)

theorem actual_bound :
    ∃ p : IndexAt S C a s → Moments.Sample k → ℝ,
      Joint (X := fun _ => Register.dim k) (witness S C a F b s e) p ∧
      ∀ u : ℝ, 1 ≤ u →
        Good R (1/13) u (fun z g => (raw S C a s z.2.2.2 g).D) p := by
  obtain ⟨p,hp⟩ := joint_observe (X := fun _ => Register.dim k)
    (f := witness S C a F b s e) (poly_witness S C a F b s e)
  refine ⟨p,hp,fun u hu => ?_⟩
  exact simultaneous (X := fun _ => Register.dim k) (f := witness S C a F b s e) hp.observation
    (fun _ _ => Survivor.positive _) (fun z g => raw_trace S C a s z.2.2.2 g)
    S.radius (η := 1/4) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (shifted_mean S C a F b s e) hu

end QuantumSwitch.Accuracy.Optimal.Program
