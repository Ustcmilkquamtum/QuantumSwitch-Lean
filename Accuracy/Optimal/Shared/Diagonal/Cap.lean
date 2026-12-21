import Accuracy.Optimal.Shared.Diagonal.Row
import Accuracy.Optimal.Precision.PanelCap
import Accuracy.Optimal.Precision.InsertionPrice

/-! # The insertion row on the enlarged A sector -/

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

def J := S.piece C a true s c c (columnUnit (x,0)) 1 1

theorem J_adj : (J S C a c s x)ᴴ = S.grpLine C a true s c 0 0 x := by
  rw [J,Setting.piece_adj,col_adj,Matrix.conjTranspose_one]
  rfl

theorem cap (I : Finset (Fin q)) (g : S.Sector C a true 0 H P Q)
    (f : Fin k → S.Evidence C a → ℂ)
    (hf : ∀ x, S.takeTape C a true Q *ᵥ f x = f x) :
    (∑ s ∈ I, weight (∑ x, (J S C a c s x)ᴴ *ᵥ f x)) ≤
      H*k*load q k * ∑ x, weight (f x) := by
  simp only [J_adj,← Setting.grpLine_value]
  refine (Finset.sum_le_sum fun s _ => S.grpLine_le C a c s true 0 f).trans ?_
  let E := S.publicSlot C a true
  let L := adjoin E (Q ⊗ₖ (1 : CMatrix (Fin k)))
  have hp : IsStarProjection L := adjoin.projection _ (GoodTape.cut_projection g.good.after)
  have hb : L * adjoin E (jointBell 0 I) * L ≤ (H*k*load q k) • (1 : CMatrix _) := by
    unfold L
    rw [adjoin.mul,adjoin.mul]
    simpa only [adjoin.scale,adjoin.one] using! adjoin.mono E (g.good.bell I)
  have h := testReal_mono hb (uncurry f)
  have hs : L *ᵥ uncurry f = uncurry f := by
    unfold L E
    rw [Setting.public_tape]
    funext ⟨i,v⟩
    conv => rhs; rw [uncurry_apply_pair,← hf i]
    rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
    simp [Matrix.mulVec,dotProduct,Matrix.one_apply,ite_mul]
  rw [show L * adjoin E (jointBell 0 I) * L = Lᴴ * adjoin E (jointBell 0 I) * L
        from by rw [show Lᴴ = L from hp.isSelfAdjoint],
      ← testReal_sandwich,hs,testReal_scale,testReal_id,weight_prod] at h
  unfold E at h
  rw [Setting.public_joint,line_public] at h
  exact h

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
