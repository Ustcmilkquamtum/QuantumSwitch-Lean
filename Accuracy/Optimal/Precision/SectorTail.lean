import Accuracy.Optimal.Precision.GoodTail
import Accuracy.Optimal.Precision.Reduction
import Accuracy.Optimal.Precision.AfterA

/-!
# A first-row sector with a uniform exceptional-weight allowance

Both the original vector and any vector with a single changed box are
tested against the smaller of the two cutoffs. The larger cutoff also
contains their images under an arbitrary change to one released symbol.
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

structure Sector (onA : Bool) (b : Bit) (H : ℝ) (P Q : CMatrix (Tape k q)) : Prop where
  good : GoodTape b (H*k*load q k) P Q
  ordinary : ∀ (p : Trial K) (F : Frames k K),
    weight ((1 - S.takeTape C a onA P) *ᵥ S.state C a F p) ≤ ((q:ℝ)^64)⁻¹
  changed : ∀ (p : Trial K) (F : Frames k K) (r : Fin (2*q)) (M : Box k K),
    Bound (q:ℝ) (Iso.expose M) →
    weight ((1 - S.takeTape C a onA P) *ᵥ
      (S.capture C a).emit p (atCall C (fills S.G S.O F) r M)) ≤ ((q:ℝ)^64)⁻¹

open Capture

structure HeadRows (T : ℝ) : Prop where
  topRow : (Film.act (MarkArray.endpoint (S.paid C a 0 1).single)
    ((S.capture C a).readTop S.G S.O a 1)).mass ≤ T
  refRow : (Film.act (MarkArray.endpoint (S.paid C a 0 1).flip.single)
    ((S.capture C a).reference S.G S.O a 0)).mass ≤ T

end Setting

def HeadPrice (K : ℕ) [NeZero K] (B : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q R), S.B = B →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (P Q : CMatrix (Tape k q)), S.Sector C a true 1 H P Q →
      S.HeadRows C a (D * scale k q)

end QuantumSwitch.Accuracy.Optimal.Precision
