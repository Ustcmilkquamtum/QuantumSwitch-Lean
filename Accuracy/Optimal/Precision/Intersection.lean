import Accuracy.Optimal.Precision.Bank
import QuantumSwitch.Channels.InverseRoot

/-!
# Simultaneous survivor projections with additive rank loss

The two group projectors generally do not commute. We use the kernel
of the sum of their complementary projections. The resulting range
lies in each survivor space and has the required codimension.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Cut

variable {T : Type} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
theorem rank_sum (A B : CMatrix T) : (A+B).rank ≤ A.rank + B.rank := by
  have hi : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,(Matrix.add_mulVec A B x).symm⟩
  exact (Submodule.finrank_mono hi).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

def nullSpace (A : CMatrix T) (h : 0 ≤ A) : CMatrix T :=
  1 - psdInvSqrt A h.posSemidef.isHermitian * A * psdInvSqrt A h.posSemidef.isHermitian

theorem null_proj {A : CMatrix T} (h : 0 ≤ A) : IsStarProjection (nullSpace A h) := by
  let W := psdInvSqrt A h.posSemidef.isHermitian
  have hw : Wᴴ = W := psdInvSqrt_isHermitian _ _
  have hs : IsStarProjection (W*A*W) := by
    refine ⟨psdInvSqrt_support_idempotent h.posSemidef,?_⟩
    change (W*A*W)ᴴ = W*A*W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hw,h.posSemidef.isHermitian.eq,
      Matrix.mul_assoc]
  exact hs.one_sub

theorem null_zero {A : CMatrix T} (h : 0 ≤ A) :
    nullSpace A h * A = 0 := by
  rw [nullSpace,Matrix.sub_mul,Matrix.one_mul,InverseRoot.support_mul h.posSemidef,sub_self]

theorem null_rank {A : CMatrix T} (h : 0 ≤ A) :
    (1-nullSpace A h).rank ≤ A.rank := by
  rw [nullSpace, sub_sub_cancel]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [DecidableEq T] in
theorem lost {A B D : CMatrix T} (hd : IsStarProjection D)
    (ha : IsStarProjection A) (hb : 0 ≤ B) (h : D * (A+B) = 0) : A * D = 0 := by
  have he : Iso.back D (A+B) = 0 := by
    rw [Iso.back, show Dᴴ = D from hd.isSelfAdjoint, h, Matrix.zero_mul]
  have hm : Iso.back D A ≤ 0 := (Iso.back_mono D (le_add_of_nonneg_right hb)).trans_eq he
  have hp : 0 ≤ Iso.back D A := (ha.nonneg.posSemidef.conjTranspose_mul_mul_same _).nonneg
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul, show Aᴴ = A from ha.isSelfAdjoint,
    Matrix.mul_assoc,← Matrix.mul_assoc A A,ha.isIdempotentElem.eq]
  exact (Matrix.mul_assoc _ _ _).symm.trans (le_antisymm hm hp)

structure Meet (P Q : CMatrix T) where
  value : CMatrix T
  projection : IsStarProjection value
  left : P * value = value
  right : Q * value = value
  cost : (1-value).rank ≤ (1-P).rank + (1-Q).rank

def meet {P Q : CMatrix T} (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    Meet P Q := by
  let h := add_nonneg hp.one_sub.nonneg hq.one_sub.nonneg
  refine ⟨nullSpace _ h,null_proj h,?_,?_,(null_rank h).trans (rank_sum _ _)⟩
  · have hh := lost (null_proj h) hp.one_sub hq.one_sub.nonneg (null_zero h)
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hh
    exact hh.symm
  · have hh := lost (null_proj h) hq.one_sub hp.one_sub.nonneg
      ((congrArg (nullSpace _ h * ·) (add_comm _ _)).trans (null_zero h))
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hh
    exact hh.symm

end Cut

end QuantumSwitch.Accuracy.Optimal.Precision
