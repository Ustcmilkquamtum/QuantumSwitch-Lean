import Accuracy.Optimal.Precision.ABPrice
import Accuracy.Optimal.Precision.BackA
import Accuracy.Optimal.Precision.FrontA
import Accuracy.Optimal.Precision.LinkRows
import Accuracy.Optimal.Precision.InsertionPrice
import Accuracy.Optimal.Precision.Remainder

/-! # Joint physical comparison for one tagged experiment -/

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

/-- The constants are for the sector, local B tests, rough B row,
paired defect, signed and unsigned directional tests, early program, head
endpoints, completed link correction, distinct front and back terms, and
the coincident A insertion, respectively. -/
def PhysicalCosts (K : ℕ) [NeZero K] (B : ℝ) : Prop :=
  ∀ H D R J W U G E L M N Y : ℝ,
    1 ≤ H → 1 ≤ D → 1 ≤ R → 1 ≤ J → 1 ≤ W → 1 ≤ U →
    1 ≤ G → 1 ≤ E → 1 ≤ L → 1 ≤ M → 1 ≤ N → 1 ≤ Y →
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {k q r : ℕ} [NeZero k] (S : Setting k K q r), S.B = B → S.Large →
      32*(Fintype.card (Tag K):ℝ)*‖fee K S.B‖ ≤ k →
      ∀ (C : Circuit k K (2*q)) (a : Tag K) (P Q V T : CMatrix (Tape k q)),
        S.Sector C a true 1 H P Q → S.Sector C a false 1 H V T →
        S.BLocal C a D → S.CoincidentLocal C a R → S.DefectLocal C a J →
        S.HasSignedRows C a W → S.HasRows C a U →
        S.HasProgram C a G → S.HeadRows C a (E * scale k q) →
        S.LinkRows C a L → S.HasFront C a V M → S.HasBack C a V N →
        S.HasInsertion C a Y →
        (S.capture C a).Costs S.G S.O a (S.paid C a 0 1) (S.mask C a) (A * scale k q)

end QuantumSwitch.Accuracy.Optimal.Precision
