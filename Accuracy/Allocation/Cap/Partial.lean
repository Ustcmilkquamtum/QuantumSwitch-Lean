import Accuracy.Allocation.Gram
import Accuracy.Score.Variation

/-! # The normalized pair Bell projection leaves a factor 1/k² -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Cap
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} {Z : CMatrix (Pair I)}

theorem component_trace (Z : CMatrix (Pair I)) (c : Color) (i : Fin r) :
    partialTraceA (component Z c c i) =
      (dim I)⁻¹ • site (1 : CMatrix (Letter I)) ((L Z)⁻¹ * pin I c * (L Z)⁻¹) i := by
  rw [← real_smul,dim, Complex.ofReal_inv, Complex.ofReal_natCast,pin_sum,Matrix.mul_sum,
    Matrix.sum_mul,site_sum]
  ext x y
  simp [partialTraceA,component,Matrix.sum_apply,Matrix.single_apply,ite_and,ite_mul,
    Finset.mul_sum]

theorem component_trace_le (hz : ‖Z‖ ≤ 1/2) (c : Color) (i : Fin r) :
    partialTraceA (component Z c c i) ≤ (2 / dim I) • (1 : CMatrix (Words r (Letter I))) := by
  have hu := ((sub_nonneg.mpr (pin_le (I := I) c)).posSemidef.mul_mul_conjTranspose_same
    (L Z)⁻¹).nonneg
  rw [L_inv_adjoint,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_nonneg] at hu
  have hv := site_mono (zero_le_one' (CMatrix (Letter I))) (hu.trans (L_inv_bound hz)) i
  rw [site_real,site_self,power_one] at hv
  rw [component_trace,div_eq_inv_mul,mul_smul]
  exact smul_le_smul_of_nonneg_left hv (by unfold dim; positivity)

theorem pair_trace_le (hz : ‖Z‖ ≤ 1/2) (c : Color) (r : ℕ) :
    partialTraceA (over Z c c (Finset.univ : Finset (Fin r))) ≤
      (2 * (r / dim I)) • (1 : CMatrix (Words r (Letter I))) := by
  have he : partialTraceA (over Z c c (Finset.univ : Finset (Fin r))) =
      ∑ i : Fin r, partialTraceA (component Z c c i) := by
    ext
    simp only [partialTraceA,over,Matrix.sum_apply]
    exact Finset.sum_comm
  rw [he]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => component_trace_le hz c i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  ring

end QuantumSwitch.Accuracy.Allocation.Cap
