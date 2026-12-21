import Accuracy.Optimal.Program.Copied

/-! # Cancellation of a fresh program tilt by a helper of probability ρ -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R : ℕ} [NeZero k] {g : Bit} {w : Fin k → ℂ} {ρ : ℝ}
open Precision.Program
variable (H : Bank k 0)

def eligible (ρ : ℝ) (F : CMatrix (Data k)) (V : BankValue k 0 R) :=
  (1/2:ℝ) • ((Fᴴ*F) ⊗ₖ V H + (1-ρ) • ordinary H (V H) + ρ • copied H V)

theorem halves {E : Type} [AddCommGroup E] [Module ℝ E] (A C : E) (ρ : ℝ) :
    (1/2:ℝ) • ((A + (ρ*(1/4)) • C) + (1-ρ) • A + ρ • (A - (1/4:ℝ) • C)) = A := by
  rw [sub_smul,one_smul,smul_sub,smul_smul]
  have he : (A + (ρ*(1/4)) • C) + (A - ρ • A) + (ρ • A - (ρ*(1/4)) • C) = A + A := by abel
  rw [he,smul_add,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

theorem eligible_le (hr : k ≤ R) (hw : lengthSq w = 1) (g : Bit)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (U : Basis k) :
    eligible H ρ (U.val * groupShift g w (rate ρ)) (value R g w) ≤
      ordinary H (value R g w H) := by
  rw [eligible,gram U g hw hp hl,Matrix.add_kronecker,Matrix.smul_kronecker]
  exact (smul_le_smul_of_nonneg_left
    (add_le_add le_rfl (smul_le_smul_of_nonneg_left (copied_le H hr hw g) hp.le))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (halves _ _ _)

end QuantumSwitch.Accuracy.Optimal.Program
