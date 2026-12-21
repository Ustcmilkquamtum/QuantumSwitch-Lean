import Accuracy.Optimal.Precision.Endpoints.Side
import Accuracy.Optimal.Precision.GoodTail
import Accuracy.Optimal.Moments.Outside
import Accuracy.Optimal.Moments.Magnitude

/-! # The joint Y test controls arbitrary superpositions of single-site transfers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

theorem probe_cost {P Q : CMatrix (Tape k q)} {A : ℝ} (h : GoodTape 1 A P Q)
    (v : EndSpace k q → ℂ) (hv : window Q *ᵥ v = v) :
    ∑ s : Fin q, weight (observe k s *ᵥ v) ≤ (k:ℝ)*A * weight v := by
  have hs (s : Fin q) : weight (observe k s *ᵥ v) = (k:ℝ) * Moments.energy (observe k s) v := by
    rw [← energy_gram,observe_star,observe_square,← Complex.ofReal_natCast,Complex.coe_smul,
      energy_scalar]
  simp only [hs,← Finset.mul_sum,← energy_sum,observe_all,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  have ha : (window Q)ᴴ = window Q := by
    simp only [window,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      show Qᴴ = Q from h.after.isSelfAdjoint]
  have hh := energy_mono (kron_mono (Matrix.PosSemidef.one (n := Fin k))
    (h.bell Finset.univ)) v
  rw [Matrix.kronecker_smul,Matrix.one_kronecker_one,energy_scalar,energy_one] at hh
  conv_lhs => rhs; rw [← hv]
  rw [energy_pull,ha]
  simp only [window,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  exact hh

theorem supported [NeZero k] (s : Fin q) (c e : Bit) (w v : EndSpace k q → ℂ) :
    ‖overlap w (transfer k s c e *ᵥ v)‖ ≤
      mag (observe k s *ᵥ w) * mag (observe k s *ᵥ v) := by
  have ht : Bound (((k:ℝ)^2)^2) (transfer k s c e) := by
    rw [← pow_mul]
    exact transfer_bound s c e
  have hp := (mag_overlap (observe k s *ᵥ w)
    (transfer k s c e *ᵥ observe k s *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (mag_bound _ (sq_nonneg _) ht) (mag_nn _))
  have he : overlap (observe k s *ᵥ w) (transfer k s c e *ᵥ observe k s *ᵥ v) =
      (k:ℂ)^2 * overlap w (transfer k s c e *ᵥ v) := by
    rw [← observe_star s, ← adjoint_pair,observe_star,Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec,Matrix.mul_assoc,absorb_right,Matrix.mul_smul,absorb_left,
      smul_smul,Matrix.smul_mulVec,overlap_smul_right,sq]
  rw [he,norm_mul,norm_pow,Complex.norm_natCast] at hp
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  exact le_of_mul_le_mul_left (hp.trans_eq (by ring)) (by positivity : 0 < (k:ℝ)^2)


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
