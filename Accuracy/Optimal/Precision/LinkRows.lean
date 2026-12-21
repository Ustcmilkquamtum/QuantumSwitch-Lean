import Accuracy.Optimal.Precision.OrderedBounds
import Accuracy.Optimal.Precision.SectorDelta

/-! # Cost of the link terms in the completed prefix row -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def completedA (v : S.Evidence C a → ℂ) (I : Finset (Fin q)) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ s ∈ I, ∑ m, S.atomA C a c e s l m *ᵥ
    (∑ r, S.differences C a F c e m r *ᵥ v)

def LinkRows (D : ℝ) : Prop :=
  ∀ (p : Trial K) (I : Finset (Fin q)) (c e : Bit), c ≠ e →
    CostsAtMost (fun w => ∑ l, weight
      (S.completedA C a (frames w) c e (S.state C a (frames w) p) I l -
        S.vRow C a p I c e l w))
      (D*(k:ℝ)^2*load q k^2)

end Setting

def LinkRowsPrice (K : ℕ) [NeZero K] (B : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k →
    ∀ (S : Setting k K q R), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K), S.LinkRows C a D

end QuantumSwitch.Accuracy.Optimal.Precision
