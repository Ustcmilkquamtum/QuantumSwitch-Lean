import Accuracy.Optimal.Shared.Diagonal.Base
import Accuracy.Optimal.Precision.PanelBudget

/-! # The two tails of a coincident insertion -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (s : Fin q) (x y : Fin k)
  {P Q V W : CMatrix (Tape k q)} {H : ℝ}

theorem base_rare (h : S.Large) (g : S.Sector C a false 1 H V W) :
    Rare q 60 (S.takeTape C a false V) (base S C a F c e p s y) := by
  exact (Rare.sum_all h.size.slots h.size.indices (fun m =>
    S.rare_mark_right C a c e s (0,y) m 1 h.size h.fee g.good.before Setting.ideal_unit
      (S.rare_first C a F c e s m p g h))).scale (by
        rw [norm_inv,Complex.norm_natCast]; exact inv_le_one_of_one_le₀ h.size.base)

theorem inserted_rare (h : S.Large) (g : S.Sector C a true 0 H P Q)
    (I : Finset (Fin q)) (l : Pair k) :
    Rare q 58 (S.takeTape C a true Q)
      (S.insertedA C a F c e (S.state C a F p) I s l) := by
  apply Rare.sum h.size.slots ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  intro t _
  exact (Rare.sum_all h.size.slots h.size.indices (fun m =>
    S.rare_mark_left C a c e t l m 1 h.size h.fee g.good Setting.ideal_unit
      (S.rare_first C a F c e t m p g h))).scale (by
        rw [norm_inv,Complex.norm_natCast]; exact inv_le_one_of_one_le₀ h.size.base)

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
