import Accuracy.Optimal.Shared.ProcessBound
import Accuracy.Optimal.Shared.ValueBound
import Accuracy.Optimal.Precision.Memory
import QuantumSwitch.Young.Trace

/-!
# The survival projector and the sum of retired directions

A cell records all retirements with multiplicity. The projector removes
only their span. It can restrict a later test even when the helper
itself continues to accept every raw direction.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker

theorem proj_trace {T : Type} [Fintype T] [DecidableEq T] {P : CMatrix T}
    (hp : IsStarProjection P) : P.trace.re = (P.rank : ℝ) := by
  rw [Young.trace_projection hp.isIdempotentElem.eq]
  simp [Matrix.rank,Matrix.toLin'_apply']
  rfl

theorem axis_self (v : Fin k → ℂ) : Shared.axis v *ᵥ v = v := by
  by_cases hv : lengthSq v = 0
  · rw [(lengthSq_eq_zero _).mp hv,Matrix.mulVec_zero]
  rw [Shared.axis,Matrix.smul_mulVec,Shared.ray_apply,← lengthSq_inner]
  simp only [Complex.coe_smul,smul_smul,inv_mul_cancel₀ hv,one_smul]

theorem shrink_annihilates {Q : CMatrix (Fin k)} (hq : IsStarProjection Q)
    (v : Fin k → ℂ) : shrink Q v * Shared.axis v = 0 := by
  have he : shrink Q v *ᵥ v = 0 := by
    calc
      _ = (shrink Q v * Q) *ᵥ v := congrArg (fun A => A *ᵥ v) (shrink_mul hq v).symm
      _ = 0 := by rw [← Matrix.mulVec_mulVec,shrink,Matrix.sub_mulVec,axis_self,
        Matrix.mulVec_mulVec,hq.isIdempotentElem.eq,sub_self]
  rw [Shared.axis,Matrix.mul_smul,Shared.ray,Matrix.mul_vecMulVec,he]
  simp

structure Survivor (k : ℕ) where
  count : ℕ
  Q : CMatrix (Fin k)
  D : CMatrix (Fin k)
  proj : IsStarProjection Q
  positive : 0 ≤ D
  orthogonal : Q * D = 0
  lost : (1-Q).trace.re ≤ count
  total : D.trace.re ≤ count

namespace Survivor

def all (k : ℕ) : Survivor k where
  count := 0
  Q := 1
  D := 0
  proj := IsStarProjection.one _
  positive := le_rfl
  orthogonal := by simp
  lost := by simp
  total := by simp

def retire (S : Survivor k) (v : Fin k → ℂ) : Survivor k where
  count := S.count + 1
  Q := shrink S.Q v
  D := S.D + Shared.axis v
  proj := shrink_proj S.proj _
  positive := add_nonneg S.positive (axis_proj _).nonneg
  orthogonal := by
    rw [Matrix.mul_add, shrink_annihilates S.proj,add_zero]
    calc
      _ = shrink S.Q v * S.Q * S.D :=
        congrArg (· * S.D) (shrink_mul S.proj v).symm
      _ = 0 := by rw [Matrix.mul_assoc,S.orthogonal,Matrix.mul_zero]
  lost := by
    rw [shrink,sub_sub_eq_add_sub,add_sub_right_comm,Matrix.trace_add,
      Complex.add_re,Nat.cast_add,Nat.cast_one]
    exact add_le_add S.lost (trace_axis _)
  total := by
    rw [Matrix.trace_add,Complex.add_re,Nat.cast_add,Nat.cast_one]
    exact add_le_add S.total (trace_axis _)

theorem trace_Q (S : Survivor k) : (k : ℝ) - S.count ≤ S.Q.trace.re := by
  have h := S.lost
  rw [Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Fintype.card_fin,
    Complex.natCast_re] at h
  linarith

theorem rank_loss (S : Survivor k) : (1-S.Q).rank ≤ S.count := by
  have h := S.lost
  rw [proj_trace S.proj.one_sub] at h
  exact_mod_cast h

theorem other_orthogonal (S : Survivor k) : S.D * S.Q = 0 := by
  have h := congrArg Matrix.conjTranspose S.orthogonal
  rw [Matrix.conjTranspose_mul, show S.Qᴴ = S.Q from S.proj.isSelfAdjoint,
    show S.Dᴴ = S.D from (Matrix.nonneg_iff_posSemidef.mp S.positive).isHermitian,
    Matrix.conjTranspose_zero] at h
  exact h

end Survivor

end QuantumSwitch.Accuracy.Optimal.Precision
