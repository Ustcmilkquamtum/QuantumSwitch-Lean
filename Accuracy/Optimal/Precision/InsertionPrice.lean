import Accuracy.Optimal.Precision.SectorDelta
import Accuracy.Optimal.Precision.LocalPrices

/-! # The coincident A transfer and derivative in the BA comparison -/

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

def diagonalA (v : S.Evidence C a → ℂ) (s : Fin q) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ
    (S.deltaFirst C a F c e s m *ᵥ v)

def insertedA (v : S.Evidence C a → ℂ) (I : Finset (Fin q)) (s : Fin q) (l : Pair k) :=
  ∑ r ∈ I ∩ Finset.Iic s, S.diagonalA C a F c e v r l

def BlockBell : Prop :=
  ∀ (I : Finset (Fin q)) (v : Fin k → S.Evidence C a → ℂ),
    (∑ t ∈ I, testLine (S.Bline C a 0 t) v) ≤
      ((k:ℝ)^2+I.card) * ∑ y, weight (v y)

structure HasInsertion (D : ℝ) : Prop where
  ref : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    (∑ t, S.atRef C a t
      (S.insertedA C a F c e (S.state C a F p) Finset.univ t)) ≤
      D*q*(k*load q k)^2
  block : ∀ (p : Trial K) (F : Frames k K) (c e : Bit) (I : Finset (Fin q)), c ≠ e →
    (∑ t ∈ I, S.atX C a t
      (S.insertedA C a F c e (S.state C a F p) I t)) ≤
      D*I.card*(k*load q k)*((k:ℝ)^2+I.card)

end Setting

def InsertionPrice (K : ℕ) [NeZero K] (B : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q R), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (P Q V W : CMatrix (Tape k q)),
      S.Sector C a true 0 H P Q → S.Sector C a false 1 H V W →
      S.BlockBell C a → S.HasInsertion C a D

end QuantumSwitch.Accuracy.Optimal.Precision
