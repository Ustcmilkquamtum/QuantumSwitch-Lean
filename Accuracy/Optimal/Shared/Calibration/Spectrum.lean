import Accuracy.Optimal.Shared.Calibration.Norm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Diagonalization of a complex unitary by the finite spectral calculus -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

variable {T : Type} [Fintype T] [DecidableEq T]

theorem unitary_angle (U : Frame T) :
    ∃ H : CMatrix T, H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = U.val := by
  let a := fun z : ℂ => (z.arg:ℂ)
  have ha : ContinuousOn a (spectrum ℂ U.val) :=
    (Matrix.finite_spectrum U.val).continuousOn _
  have hh : IsSelfAdjoint (cfc a U.val) := by
    rw [isSelfAdjoint_iff,← cfc_star]
    simp [a]
  refine ⟨cfc a U.val,hh,?_⟩
  rw [← CFC.complex_exp_eq_normedSpace_exp,← cfc_comp_smul ..,← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ U.val]
  apply cfc_congr
  intro z hz
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [spectrum.norm_eq_one_of_unitary U.property hz,Complex.ofReal_one,one_mul] at he
  simpa [a,mul_comm] using he

theorem exp_diagonal_unitary (W : Frame T) (f : T → ℂ) :
    NormedSpace.exp (W.val * Matrix.diagonal f * W.valᴴ) =
      W.val * Matrix.diagonal (fun i => Complex.exp (f i)) * W.valᴴ := by
  have hi : W.val⁻¹ = W.valᴴ :=
    Matrix.inv_eq_left_inv (show W.valᴴ * W.val = 1 from Matrix.mem_unitaryGroup_iff'.mp W.property)
  have hw : IsUnit W.val := Unitary.isUnit_coe
  rw [← hi,Matrix.exp_conj _ _ hw,Matrix.exp_diagonal,Pi.exp_def]
  simp only [Complex.exp_eq_exp_ℂ]

theorem unitary_spectral (U : Frame T) :
    ∃ (W : Frame T) (φ : T → ℝ), U.val =
      W.val * Matrix.diagonal (fun i => Complex.exp ((φ i:ℂ) * Complex.I)) * W.valᴴ := by
  obtain ⟨H,h,hU⟩ := unitary_angle U
  let W : Frame T := h.eigenvectorUnitary
  let d := fun i => (h.eigenvalues i : ℂ)
  have hh : H = W.val * Matrix.diagonal d * W.valᴴ := by
    change H = W.val * Matrix.diagonal d * star W.val
    simpa [W,d,Function.comp_def,Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  refine ⟨W,h.eigenvalues,?_⟩
  rw [← hU]
  refine (congrArg (fun A : CMatrix T => NormedSpace.exp (Complex.I • A)) hh).trans ?_
  change NormedSpace.exp (Complex.I • (W.val * Matrix.diagonal d * W.valᴴ)) = _
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul,exp_diagonal_unitary]
  simp only [Pi.smul_apply,smul_eq_mul,d,mul_comm Complex.I]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
