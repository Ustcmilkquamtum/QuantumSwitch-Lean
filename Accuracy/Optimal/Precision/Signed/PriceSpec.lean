import Accuracy.Optimal.Precision.SignedRows
import Accuracy.Optimal.Precision.AunitAction

/-! # A common squared-cost price on the A tape alone -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

def cutMark (I : Finset (Fin q)) (c e : Bit) (x : Fin k) (v : Fin k → ℂ) :
    CMatrix (Tape k q × Fin k) :=
  (k:ℂ)⁻¹ • ∑ i, ∑ j, (∑ s ∈ I, atSite s (mark c e x v i j)) ⊗ₖ
    (Matrix.single i j (1:ℂ))

variable [NeZero k] [NeZero K]

def liftPrice (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)
    (P : CMatrix (Tape k q)) : CMatrix (S.Evidence C a) :=
  Iso.perm (P ⊗ₖ (1 : CMatrix (S.Rest C a))) (S.dropTape C a) (S.dropTape C a)

def Prices (K : ℕ) [NeZero K] (c B : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q (radius k q c)), S.c = c → S.B = B →
    ∀ (C : Circuit k K (2*q)) (a : Tag K) (p : Trial K) (I : Finset (Fin q))
      (i j : Bit), i ≠ j →
    ∃ P : CMatrix (Tape k q), 0 ≤ P ∧
      (∀ (x : Fin k) (v : Fin k → ℂ), weight v = 1 →
        (cutMark I i j x v)ᴴ * cutMark I i j x v ≤ P ⊗ₖ (1 : CMatrix (Fin k))) ∧
      (Film.act (liftPrice S C a P) (S.packet C a p).field).mass ≤
        D * (((k:ℝ) + load q k) / k)^2


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
