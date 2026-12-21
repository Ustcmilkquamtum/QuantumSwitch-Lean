import Accuracy.Optimal.Precision.DarkTests

/-! # The derivative on the last site of a distinct BA pair -/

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

def backFirst (v : S.Evidence C a → ℂ) (I : Finset (Fin q)) (r : Fin q) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ s ∈ I ∩ Finset.Iio r, ∑ m,
    S.atomA C a c e s l m *ᵥ (S.deltaFirst C a F c e r m *ᵥ v)

def backLast (v : S.Evidence C a → ℂ) (I : Finset (Fin q)) (r : Fin q) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ s ∈ I ∩ Finset.Iic r, ∑ m,
    S.atomA C a c e s l m *ᵥ (S.deltaLast C a F c e r m *ᵥ v)

structure HasBack (V : CMatrix (Tape k q)) (D : ℝ) : Prop where
  first : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (I : Finset (Fin q)) (r : Fin q) (l : Pair k), (S.law C a F).filtration.Last (atA r)
      (S.backFirst C a F c e (S.state C a F p) I r l)
  last : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (I : Finset (Fin q)) (r : Fin q) (l : Pair k), (S.law C a F).filtration.Last (atB r)
      (S.backLast C a F c e (S.state C a F p) I r l)
  rareFirst : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (I : Finset (Fin q)) (r : Fin q) (l : Pair k), Rare q 44 (S.takeTape C a false V)
      (S.backFirst C a F c e (S.state C a F p) I r l)
  rareLast : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (I : Finset (Fin q)) (r : Fin q) (l : Pair k), Rare q 44 (S.takeTape C a false V)
      (S.backLast C a F c e (S.state C a F p) I r l)
  costFirst : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (I : Finset (Fin q)) (r : Fin q),
    (∑ l, weight (S.backFirst C a F c e (S.state C a F p) I r l)) ≤
      D * I.card / k
  costLast : ∀ (p : Trial K) (F : Frames k K) (c e : Bit), c ≠ e →
    ∀ (I : Finset (Fin q)) (r : Fin q),
    (∑ l, weight (S.backLast C a F c e (S.state C a F p) I r l)) ≤
      D * I.card / k

end Setting

def BackAPrice (K : ℕ) [NeZero K] (B : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k →
    ∀ (S : Setting k K q R), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (V W : CMatrix (Tape k q)), S.Sector C a false 1 H V W →
      S.HasBack C a V D

end QuantumSwitch.Accuracy.Optimal.Precision
