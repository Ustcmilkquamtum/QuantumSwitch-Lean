import Accuracy.TwoSidedCorrection.OperatorNorm
import QIT.States.TraceNorm.Variational
import QIT.Util.Matrix.KroneckerNorm

/-!
# From the common amplitude to the channel error

Accuracy note §S4.F, equation (114). The residual Kraus index is separate
from the two logical environments. The estimate is uniform over every finite
reference type. No assumption about commutation with a reference input is used.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β κ r : Type*} [Fintype α] [Fintype β] [Fintype κ] [Fintype r]
  [DecidableEq α] [DecidableEq β] [DecidableEq r]

/-- The trace pairing is controlled by the operator norm of the second
factor and the trace norm of the first. -/
theorem abs_trace_mul_le_opNorm (X K : Matrix α α ℂ) :
    ‖(X * K).trace‖ ≤ ‖K‖ * traceNorm X := by
  rcases eq_or_ne K 0 with h | h
  · simp [h]
  have hp := norm_pos_iff.mpr h
  let c : ℂ := (‖K‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖K‖⁻¹ := by
    simp only [c, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hunit : ‖c • K‖ ≤ 1 := by
    rw [norm_smul, hc, inv_mul_cancel₀ hp.ne']
  have hpair := traceNorm_variational_contraction_abs_trace_le X (c • K)
    ((opNorm_le_one_iff_gram_le_one _).mp hunit)
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.abs, norm_smul, hc] at hpair
  exact (inv_mul_le_iff₀ hp).mp hpair

/-- Rectangular ideal-property bound. A and B may act on different sides
of an arbitrary, possibly non-Hermitian X. -/
theorem traceNorm_sandwich_le (A B : Matrix β α ℂ) (X : Matrix α α ℂ) :
    traceNorm (A * X * Bᴴ) ≤ ‖A‖ * ‖B‖ * traceNorm X := by
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (A * X * Bᴴ)
  have hu : ‖(U : Matrix β β ℂ)‖ ≤ 1 := by
    apply opNorm_le_one_of_isometry
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr : (A * X * Bᴴ * (U : Matrix β β ℂ)).trace =
      (X * (Bᴴ * (U : Matrix β β ℂ) * A)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← hU, htr]
  refine (abs_trace_mul_le_opNorm X _).trans
    (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg _))
  refine (l2_opNorm_mul _ _).trans ?_
  rw [mul_comm ‖A‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [l2_opNorm_conjTranspose] using right_contraction hu Bᴴ

/-- The difference of the two common-amplitude actions is bounded by
twice the amplitude error, before the remaining Kraus operators are added. -/
theorem common_amplitude_error (K S : Matrix β α ℂ) (X : Matrix α α ℂ)
    (hk : ‖K‖ ≤ 1) (hs : ‖S‖ ≤ 1) :
    traceNorm (K * X * Kᴴ - S * X * Sᴴ) ≤ 2 * ‖K - S‖ * traceNorm X := by
  have hid : K * X * Kᴴ - S * X * Sᴴ =
      (K - S) * X * Kᴴ + S * X * (K - S)ᴴ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, conjTranspose_sub, Matrix.mul_sub,
      sub_add_sub_cancel]
  rw [hid, two_mul, add_mul]
  refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (traceNorm_sandwich_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hk)
        (traceNorm_nonneg _))
  · exact (traceNorm_sandwich_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hs)
        (traceNorm_nonneg _))

/-- The residual contribution is positive. Its trace is controlled by its
effect, independently of the number of residual Kraus operators. -/
theorem residual_traceNorm_le (R : κ → Matrix β α ℂ) (X : Matrix α α ℂ)
    (hx : X.PosSemidef) :
    traceNorm (∑ i, R i * X * (R i)ᴴ) ≤ ‖∑ i, (R i)ᴴ * R i‖ * traceNorm X := by
  have hps : (∑ i, R i * X * (R i)ᴴ).PosSemidef :=
    posSemidef_sum Finset.univ fun i _ => hx.mul_mul_conjTranspose_same (R i)
  have htr : (∑ i, R i * X * (R i)ᴴ).trace =
      (X * (∑ i, (R i)ᴴ * R i)).trace := by
    rw [Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm _ X]
  rw [traceNorm_posSemidef_eq_trace_re _ hps, htr]
  exact (Complex.re_le_norm _).trans (abs_trace_mul_le_opNorm _ _)

/-- Equation (114) without spectator wires. The bound is homogeneous in
the positive input and also covers subnormalized inputs. -/
theorem joint_error (K S : Matrix β α ℂ) (R : κ → Matrix β α ℂ)
    (X : Matrix α α ℂ) (hx : X.PosSemidef)
    (hs : Sᴴ * S = 1) (hcomplete : Kᴴ * K + ∑ i, (R i)ᴴ * R i = 1) :
    traceNorm (K * X * Kᴴ + (∑ i, R i * X * (R i)ᴴ) - S * X * Sᴴ) ≤
      4 * ‖K - S‖ * traceNorm X := by
  have hres : ∑ i, (R i)ᴴ * R i = 1 - Kᴴ * K := by
    exact eq_sub_of_add_eq' hcomplete
  have hk : Kᴴ * K ≤ 1 := by
    rw [Matrix.le_iff, ← hres]
    exact posSemidef_sum Finset.univ fun i _ => posSemidef_conjTranspose_mul_self (R i)
  have hprojection := common_amplitude_error K S X
    ((opNorm_le_one_iff_gram_le_one K).mpr hk) (opNorm_le_one_of_isometry hs)
  have hresidual := residual_traceNorm_le R X hx
  rw [hres] at hresidual
  have hresidual' := hresidual.trans
    (mul_le_mul_of_nonneg_right (gram_deficit_le hs hk) (traceNorm_nonneg _))
  rw [add_sub_right_comm]
  refine (traceNorm_add_le _ _).trans ((add_le_add hprojection hresidual').trans ?_)
  exact le_of_eq (by ring)

/-- Lift a rectangular matrix by the identity on a finite reference. -/
def withRef (r : Type*) [DecidableEq r] (A : Matrix β α ℂ) :=
  Matrix.kronecker A (1 : Matrix r r ℂ)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem withRef_gram (A : Matrix β α ℂ) :
    (withRef r A)ᴴ * withRef r A = withRef r (Aᴴ * A) := by
  simp only [withRef, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem withRef_norm_sub_le (K S : Matrix β α ℂ) :
    ‖withRef r K - withRef r S‖ ≤ ‖K - S‖ := by
  have hsub : withRef r K - withRef r S = withRef r (K - S) := by
    ext i j
    simp [withRef, Matrix.kronecker, sub_mul]
  rw [hsub, withRef, matrix_l2_opNorm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) (opNorm_one_le r)

omit [Fintype α] [DecidableEq β] in
theorem withRef_complete (K : Matrix β α ℂ) (R : κ → Matrix β α ℂ)
    (hcomplete : Kᴴ * K + ∑ i, (R i)ᴴ * R i = 1) :
    (withRef r K)ᴴ * withRef r K + ∑ i, (withRef r (R i))ᴴ * withRef r (R i) = 1 := by
  simp only [withRef_gram]
  have hadd : withRef r (Kᴴ * K) + ∑ i, withRef r ((R i)ᴴ * R i) =
      withRef r (Kᴴ * K + ∑ i, (R i)ᴴ * R i) := by
    ext x y
    simp [withRef, Matrix.kronecker, Matrix.sum_apply, Finset.sum_mul, add_mul]
  rw [hadd, hcomplete]
  exact Matrix.one_kronecker_one

/-- Equation (114) for every finite reference and every density matrix on
the joint input. The amplitude distance on the right uses no reference. -/
theorem joint_error_withRef (K S : Matrix β α ℂ) (R : κ → Matrix β α ℂ)
    (X : Matrix (α × r) (α × r) ℂ) (hx : X.PosSemidef) (htr : X.trace = 1)
    (hs : Sᴴ * S = 1) (hcomplete : Kᴴ * K + ∑ i, (R i)ᴴ * R i = 1) :
    traceNorm (withRef r K * X * (withRef r K)ᴴ +
      (∑ i, withRef r (R i) * X * (withRef r (R i))ᴴ) -
      withRef r S * X * (withRef r S)ᴴ) ≤ 4 * ‖K - S‖ := by
  have hS : (withRef r S)ᴴ * withRef r S = 1 := by
    rw [withRef_gram, hs]
    exact Matrix.one_kronecker_one
  have h := joint_error (withRef r K) (withRef r S) (fun i => withRef r (R i))
    X hx hS (withRef_complete K R hcomplete)
  rw [traceNorm_posSemidef_eq_trace_re _ hx, htr, Complex.one_re, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (withRef_norm_sub_le K S) (by norm_num))

end

end QuantumSwitch.Accuracy.TwoSided
