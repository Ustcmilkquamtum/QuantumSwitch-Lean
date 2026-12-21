import Accuracy.Optimal.Precision.DarkTests

/-! # A free derivative followed by the transfer in the BA action -/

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

def frontA (v : S.Evidence C a → ℂ) (s : Fin q) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ
    S.freeD C a F c e m (Finset.Iio s) v

structure HasFront (V : CMatrix (Tape k q)) (D : ℝ) : Prop where
  last : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (s : Fin q) (l : Pair k), (S.law C a F).filtration.Last (atA s)
      (S.frontA C a F c e (S.state C a F p) s l)
  rare : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (s : Fin q) (l : Pair k), Rare q 44 (S.takeTape C a false V)
      (S.frontA C a F c e (S.state C a F p) s l)
  cost : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    (∑ s, ∑ l, weight (S.frontA C a F c e (S.state C a F p) s l)) ≤
      D*q*k*load q k

end Setting

def FrontAPrice (K : ℕ) [NeZero K] (B : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k →
    ∀ (S : Setting k K q R), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (P Q V W : CMatrix (Tape k q)),
      S.Sector C a true 1 H P Q → S.Sector C a false 1 H V W →
      S.HasFront C a V D

end QuantumSwitch.Accuracy.Optimal.Precision
