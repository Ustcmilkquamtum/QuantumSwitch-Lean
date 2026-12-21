import Accuracy.Optimal.Precision.LocalPrices
import Accuracy.Optimal.Precision.Reduction

/-! # The early U row after the common projection -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open MeasureTheory

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def OrdinaryBell (H : ℝ) : Prop :=
  ∀ (p : Trial K) (F : Frames k K),
    (∑ s, testReal (S.refA C a s) (S.state C a F p)) ≤ H*k*load q k

def HasProgram (D : ℝ) : Prop :=
  ∀ (p : Trial K) (c e : Bit), c ≠ e →
    (∫ w, weight (∑ s, S.firstClipped C a (frames w) c e
      (S.state C a (frames w) p) s) ∂World.law k K) ≤ D*load q k^3

end Setting

def ProgramPrice (K : ℕ) [NeZero K] (c B : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q (radius k q c)), S.c = c → S.B = B →
    Prior.Allowed S.O (price q k) S.G →
    ∀ (C : Circuit k K (2*q)) (a : Tag K), S.OrdinaryBell C a H → S.HasProgram C a D

end QuantumSwitch.Accuracy.Optimal.Precision
