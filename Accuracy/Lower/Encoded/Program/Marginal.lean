import Accuracy.Lower.Encoded.Program.Reindex
import QuantumSwitch.Young.Trace

/-!
# The marginal on both lists of input halves is maximally mixed
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {m : ℕ}

theorem choi_marginal (A : Channel T T) :
    partialTraceB (Port.choiState A).matrix = (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix T) := by
  change MatrixMap.partialTraceB T T _ = _
  rw [Port.choiState_matrix,map_smul]
  exact congrArg ((Fintype.card T : ℂ)⁻¹ • ·)
    ((MatrixMap.isTracePreserving_iff_partialTraceB_choi _).mp A.tracePreserving)

theorem list_marginal (A : Channel T T) (m : ℕ) :
    partialTraceB ((Words.productState (Port.choiState A) m).matrix.submatrix
      (splitReg T m).symm (splitReg T m).symm) =
      ((Fintype.card T : ℂ)⁻¹)^m • (1 : CMatrix (Words m T)) := by
  have ht : Words.tensor (fun _ : Fin m => partialTraceB (Port.choiState A).matrix) =
      ((Fintype.card T : ℂ)⁻¹)^m • (1 : CMatrix (Words m T)) := by
    simp only [choi_marginal,Words.tensor_smul,Words.tensor_one,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  rw [← ht]
  ext x y
  rw [Words.tensor_entry]
  simp only [partialTraceB,Matrix.submatrix_apply,Words.productState_entry]
  rw [Fintype.prod_sum]
  rfl

theorem trace_regroup {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (M : CMatrix X) (N : CMatrix Y) :
    (M * N.submatrix e e).trace = (M.submatrix e.symm e.symm * N).trace := by
  have hu (D : CMatrix X) : D.trace = (D.submatrix e.symm e.symm).trace :=
    (e.symm.sum_comp (fun x => D x x)).symm
  rw [hu,← Matrix.submatrix_mul_equiv _ _ _ e.symm _]
  simp

theorem list_moment (A : Channel T T) (Q : CMatrix (Words m T)) :
    ((Words.productState (Port.choiState A) m).matrix * projector Q).trace =
      ((Fintype.card T : ℂ)⁻¹)^m * Q.trace := by
  rw [projector,trace_regroup]
  refine (trace_mul_kronecker_one_right_eq_partialTraceB
    ((Words.productState (Port.choiState A) m).matrix.submatrix (splitReg T m).symm
      (splitReg T m).symm) Q).trans ?_
  rw [list_marginal,
    Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]

theorem list_bad (A : Channel T T) (Q : CMatrix (Words m T)) :
    1 - ((Words.productState (Port.choiState A) m).matrix * projector Q).trace =
      ((Fintype.card T : ℂ)⁻¹)^m * (1-Q).trace := by
  have he : ((Fintype.card T : ℂ)⁻¹)^m * (1 : CMatrix (Words m T)).trace = 1 := by
    rw [← list_moment A,projector_one,Matrix.mul_one,QIT.State.trace_eq_one]
  rw [list_moment,Matrix.trace_sub,mul_sub,he]

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
