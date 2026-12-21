import Accuracy.Optimal.Precision.Endpoints.Cells
import Accuracy.Optimal.Precision.GoodTail

/-! # The unnormalized Bell test on the Y coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

def probe (s : Fin q) (i j : Fin k) : CMatrix (EndSpace k q) :=
  (1 : CMatrix (Fin k)) ⊗ₖ (atSite s (EX 1 i j) ⊗ₖ columnUnit (i,j))

def observe (k : ℕ) (s : Fin q) := ∑ i : Fin k, ∑ j, probe s i j

variable (s : Fin q)

theorem form (i j : Fin k) :
    EX 1 i j = expose (groups fun _ => (1 : CMatrix (Fin k)) ⊗ₖ columnUnit (i,j)) := by
  simp [EX]

theorem probe_star (i j : Fin k) : (probe s i j)ᴴ = probe s j i := by
  simp only [probe,form,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    site_adjoint,expose_star,groups_adjoint,col_adj]

theorem probe_mul (i j l m : Fin k) :
    probe s i j * probe s l m = if j = l then probe s i m else 0 := by
  simp only [probe,form,← Matrix.mul_kronecker_mul,Matrix.one_mul,SiteOp.mul,expose_mul,
    groups_mul,col_mul]
  split <;> simp

theorem observe_star : (observe k s)ᴴ = observe k s := by
  simp only [observe,Matrix.conjTranspose_sum,probe_star]
  rw [Finset.sum_comm]

theorem observe_square : observe k s * observe k s = (k:ℂ) • observe k s := by
  simp only [observe,Matrix.sum_mul,Matrix.mul_sum,probe_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [Finset.sum_comm]

def window (P : CMatrix (Tape k q)) : CMatrix (EndSpace k q) :=
  (1 : CMatrix (Fin k)) ⊗ₖ (P ⊗ₖ (1 : CMatrix (Fin k)))

theorem observe_all :
    ∑ s : Fin q, observe k s =
      (1 : CMatrix (Fin k)) ⊗ₖ jointBell 1 (Finset.univ : Finset (Fin q)) := by
  simp only [jointBell,observe,probe,Iso.left_sum]


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
