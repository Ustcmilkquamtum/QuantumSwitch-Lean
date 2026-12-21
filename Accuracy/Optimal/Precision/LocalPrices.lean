import Accuracy.Optimal.Precision.AfterA
import Accuracy.Optimal.Precision.DirectedBell

/-!
# Positive tests at the last B transfer

All Bell forms here are unnormalised. Each extra factor of k in the
denominators below accounts for that convention.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {X : Type} [Fintype X]

def testLine (M : Fin k → Fin k → CMatrix X) (v : Fin k → X → ℂ) : ℝ :=
  ∑ y, ∑ z, (overlap (v y) (M y z *ᵥ v z)).re

def testPair (M : Fin k → Fin k → CMatrix X) (v : Pair k → X → ℂ) : ℝ :=
  ∑ x, testLine M (fun y => v (x,y))

def testReal (M : CMatrix X) (v : X → ℂ) : ℝ :=
  (overlap v (M *ᵥ v)).re

def testRef (M : CMatrix X) (v : Pair k → X → ℂ) : ℝ :=
  ∑ l, testReal M (v l)

open Shared Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def Aline (b : Bit) (t : Fin q) (y z : Fin k) : CMatrix (S.Evidence C a) :=
  attach C (S.campaign a) (leftTape C (S.campaign a) (atSite t (EX b y z))) 1

def refA (t : Fin q) : CMatrix (S.Evidence C a) :=
  ∑ y, ∑ z, attach C (S.campaign a)
    (leftTape C (S.campaign a) (atSite t (EX 1 y z))) (columnUnit (y,z))

def refB (t : Fin q) : CMatrix (S.Evidence C a) :=
  ∑ y, ∑ z, attach C (S.campaign a)
    ((S.staged C a).rightTape (fun _ => atSite t (EX 1 y z))) (columnUnit (y,z))

def atX (t : Fin q) (v : Pair k → S.Evidence C a → ℂ) :=
  testPair (S.Bline C a 0 t) v

def atY (t : Fin q) (v : Pair k → S.Evidence C a → ℂ) :=
  testPair (S.Bline C a 1 t) v

def atRef (t : Fin q) (v : Pair k → S.Evidence C a → ℂ) :=
  testRef (S.refB C a t) v

def columnBill (t : Fin q) (v : Pair k → Pair k → S.Evidence C a → ℂ) :=
  (∑ m, S.atX C a t (fun l => v l m)) + (∑ l, S.atY C a t (v l))

def sideBill (t : Fin q) (v : Pair k → S.Evidence C a → ℂ) :=
  S.atX C a t v + S.atRef C a t v

structure BLocal (D : ℝ) : Prop where
  single : ∀ (F : Frames k K) (c e : Bit) (t : Fin q)
    (v : Pair k → S.Evidence C a → ℂ),
    c ≠ e → (∀ l, (S.law C a F).filtration.Past (atB t) (v l)) →
    weight ((k:ℂ)⁻¹ • ∑ l, S.rowB C a c e t l *ᵥ v l) ≤
      D / (k:ℝ)^4 * S.sideBill C a t v
  double : ∀ (F : Frames k K) (c e : Bit) (t : Fin q)
    (v : Pair k → Pair k → S.Evidence C a → ℂ),
    c ≠ e → (∀ l m, (S.law C a F).filtration.Past (atB t) (v l m)) →
    weight (((k:ℂ)⁻¹)^2 • ∑ l, ∑ m, S.atomB C a c e t l m *ᵥ v l m) ≤
      D / (k:ℝ)^5 * S.columnBill C a t v
  free : ∀ (c e : Bit) (t : Fin q) (v : Pair k → S.Evidence C a → ℂ),
    c ≠ e → (∑ m, weight ((k:ℂ)⁻¹ • ∑ l, S.atomB C a c e t l m *ᵥ v l)) ≤
      D / k * S.atX C a t v

end Setting

def BLocalPrice : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ {k K q R : ℕ} [NeZero k] [NeZero K]
    (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K), S.BLocal C a D

end QuantumSwitch.Accuracy.Optimal.Precision
