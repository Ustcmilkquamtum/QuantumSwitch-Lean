import Accuracy.Optimal.Precision.Connection.Stack

/-! # The completed row differs from the A derivative by the sliced link -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared World Film
namespace Connection

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q)

variable (p : Trial K) (I : Finset (Fin q)) (w : World k K)

def term (l : Pair k) := (k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ
  ((S.packet C a p).links c e S.G S.O m w)

theorem completed (l : Pair k) :
    S.completedA C a (frames w) c e (S.state C a (frames w) p) I l -
      S.vRow C a p I c e l w = ∑ s ∈ I, term S C a c e s p w l := by
  simp only [Setting.completedA,Setting.vRow,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    latent_apply,term,Wave.links,ContinuousMap.sub_apply,Setting.pulse_corrected,
    Matrix.mulVec_sub,Finset.sum_sub_distrib,← Finset.smul_sum,smul_sub]
  rfl

theorem entry_total :
    (∑ l, weight (term S C a c e s p w l)) =
      ‖fee K S.B‖^2/k * weight (sliceWave S C a c e s p w) := by
  unfold term
  rw [price_at,slice_charge]

theorem whole :
    (∑ l, weight
      (S.completedA C a (frames w) c e (S.state C a (frames w) p) I l -
        S.vRow C a p I c e l w)) ≤
      (I.card:ℝ) * (‖fee K S.B‖^2/k * ∑ s ∈ I, weight (sliceWave S C a c e s p w)) := by
  simp only [completed]
  refine (Finset.sum_le_sum (fun l _ => weight_sum_le I
    (fun s => term S C a c e s p w l))).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [entry_total,← Finset.mul_sum]


end Connection

end QuantumSwitch.Accuracy.Optimal.Precision
