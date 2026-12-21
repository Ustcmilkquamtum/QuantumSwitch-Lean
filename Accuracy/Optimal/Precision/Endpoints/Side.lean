import Accuracy.Optimal.Moments.Magnitude
import Accuracy.Optimal.Precision.Endpoints.Observe

/-! # A local transfer is supported on the Bell test at both ends -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

variable (s : Fin q) (c e : Bit)

theorem left_unit (i j x y z w : Fin k) :
    probe s i j * atom s c e (x,z) (y,w) =
      if j = z then atom s c e (x,i) (y,w) else 0 := by
  simp only [probe,atom,point,form,stripCell,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    SiteOp.mul,expose_mul,groups_move,col_mul]
  split <;> simp

theorem left_atom (x y z w : Fin k) :
    observe k s * atom s c e (x,z) (y,w) =
      ∑ i, atom s c e (x,i) (y,w) := by
  simp [observe,Matrix.sum_mul,left_unit]

theorem absorb_left :
    observe k s * transfer k s c e = (k:ℂ) • transfer k s c e := by
  simp only [transfer,Fintype.sum_prod_type,Matrix.mul_sum,left_atom]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_comm

theorem absorb_right :
    transfer k s c e * observe k s = (k:ℂ) • transfer k s c e := by
  have h := congrArg Matrix.conjTranspose (absorb_left (k := k) s e c)
  simpa only [Matrix.conjTranspose_mul,observe_star,transfer_star,Matrix.conjTranspose_smul,
    star_natCast] using h

theorem transfer_bound : Bound ((k:ℝ)^4) (transfer k s c e) := by
  intro v
  let A := transfer k s c e
  let B := transfer k s e e
  have he : Aᴴ*A = (k:ℂ)^2 • B := by unfold A; rw [transfer_star,transfer_mul]
  have hb : Bᴴ*B = (k:ℂ)^2 • B := by unfold B; rw [transfer_star,transfer_mul]
  have hm : mag (B *ᵥ v) ≤ (k:ℝ)^2 * mag v := by
    have h := mag_adjoint v B
    rw [Matrix.mulVec_mulVec,hb,Matrix.smul_mulVec,mag_scale,norm_pow,Complex.norm_natCast] at h
    rcases (mag_nn (B *ᵥ v)).eq_or_lt with h₀|h₀
    · rw [← h₀]
      exact mul_nonneg (sq_nonneg _) (mag_nn _)
    exact le_of_mul_le_mul_right (by nlinarith only [h]) h₀
  have hu := mag_adjoint v A
  rw [Matrix.mulVec_mulVec,he,Matrix.smul_mulVec,mag_scale,norm_pow,Complex.norm_natCast] at hu
  refine (mag_sq (A *ᵥ v)).symm.le.trans (hu.trans ?_)
  rw [← mag_sq v]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    (mag_nn _)).trans_eq (by ring)


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
