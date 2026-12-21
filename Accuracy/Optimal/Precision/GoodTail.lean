import Accuracy.Optimal.Precision.DirectedBell
import Accuracy.Optimal.Precision.MaskFix

/-!
# A first-row estimate with one changed emission

The initial cutoff applies after an arbitrary exceptional box. The
slightly larger cutoff absorbs a subsequent one-site action, even when
it replaces a vacant symbol or changes a visible group.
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

open Moments Shared
open scoped MatrixOrder ComplexOrder

variable {q R : ℕ}

def jointBell (b : Bit) (T : Finset (Fin q)) :
    CMatrix (Tape k q × Fin k) :=
  ∑ s ∈ T, ∑ y, ∑ z, atSite s (EX b y z) ⊗ₖ columnUnit (y,z)

structure GoodTape (b : Bit) (A : ℝ) (P Q : CMatrix (Tape k q)) : Prop where
  before : IsStarProjection P
  after : IsStarProjection Q
  covers : Q * P = P
  single : ∀ s (M : CMatrix (Release k)), Q * atSite s M * P = atSite s M * P
  bell : ∀ T : Finset (Fin q),
    (Q ⊗ₖ (1 : CMatrix (Fin k))) * jointBell b T * (Q ⊗ₖ (1 : CMatrix (Fin k))) ≤
      A • (1 : CMatrix (Tape k q × Fin k))

namespace Setting

open PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K)

def takeTape (isA : Bool) (P : CMatrix (Tape k q)) : CMatrix (S.Evidence C a) :=
  attach C (S.campaign a) (if isA then leftTape C (S.campaign a) P
    else (S.staged C a).rightTape (fun _ => P)) 1

def OneChange (A : ℝ) (isA : Bool) (P : CMatrix (Tape k q)) : Prop :=
  ∀ (p : Trial K) (F : Frames k K) (r : Fin (2*q)) (M : Box k K) (d : ℝ),
    0 ≤ d → Bound d (Iso.expose M) →
    weight ((1 - S.takeTape C a isA P) *ᵥ
      (S.capture C a).emit p (atCall C (fills S.G S.O F) r M)) ≤
        A * d * Real.exp (-(k * load q k / A))

end Setting

def GoodTail : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ A : ℝ, 1 ≤ A ∧ ∃ k₀ : ℕ,
    ∀ {k K q R : ℕ} [NeZero k] [NeZero K], k₀ ≤ k → Real.sqrt k ≤ load q k →
      Fintype.card (Key K) * (6 * (R : ℝ)) ≤ H*k*load q k →
    ∀ (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (isA : Bool) (b : Bit), isA = true ∨ b = 1 →
    ∃ P Q : CMatrix (Tape k q), GoodTape b (A*k*load q k) P Q ∧
      S.OneChange C a A isA P

end QuantumSwitch.Accuracy.Optimal.Precision
