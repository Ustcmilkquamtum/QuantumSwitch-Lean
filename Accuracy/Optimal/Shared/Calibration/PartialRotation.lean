import Accuracy.Optimal.Shared.Calibration.Norm
import Accuracy.Optimal.Precision.Carrier
import Accuracy.Optimal.Shared.Rank

/-!
# Rotating one part of an orthogonal decomposition

A matrix exchanging the two spaces becomes real-linear in the local
rotation when conjugated. The larger of the two spaces can always be
chosen as the rotation space.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar Precision

variable {T : Type} [Fintype T] [DecidableEq T] {P X : CMatrix T}

structure Exchanges (P X : CMatrix T) : Prop where
  proj : IsStarProjection P
  left : P * X * P = 0
  right : (1-P) * X * (1-P) = 0

theorem Exchanges.large (h : Exchanges P X) :
    ∃ Q : CMatrix T, Exchanges Q X ∧ Fintype.card T ≤ 2*Q.rank := by
  by_cases hp : Fintype.card T ≤ 2*P.rank
  · exact ⟨P,h,hp⟩
  have hr := rank_sum_le (1-P) P
  rw [sub_add_cancel,Matrix.rank_one] at hr
  exact ⟨1-P,⟨h.proj.one_sub,h.right,by rw [sub_sub_cancel]; exact h.left⟩,by omega⟩

namespace Part

variable (V : Carrier P)

def put (Y : CMatrix V.space) : CMatrix T := V.put * Y * V.putᴴ

omit [DecidableEq T] in
theorem put_left (Y : CMatrix V.space) : P * put V Y = put V Y := by
  rw [put,← Matrix.mul_assoc,← Matrix.mul_assoc,V.fixed]

omit [DecidableEq T] in
theorem put_right (Y : CMatrix V.space) : put V Y * P = put V Y := by
  calc
    _ = put V Y * (V.put * V.putᴴ) := congrArg (put V Y * ·) V.image.symm
    _ = _ := by rw [put,← Matrix.mul_assoc,Matrix.mul_assoc _ V.putᴴ V.put,V.iso,
      Matrix.mul_one]

omit [DecidableEq T] in
theorem put_adj (Y : CMatrix V.space) : (put V Y)ᴴ = put V Yᴴ := by
  rw [put,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,put]

omit [DecidableEq T] in
theorem put_mul (Y Z : CMatrix V.space) : put V Y * put V Z = put V (Y*Z) := by
  unfold put
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.putᴴ,V.iso,Matrix.one_mul]

omit [DecidableEq T] in
theorem put_one : put V 1 = P := by rw [put,Matrix.mul_one,V.image]

def rotate (hp : IsStarProjection P) (U : Frame V.space) : Frame T :=
  ⟨put V U.val + (1-P),by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (put V U.val + (1-P)) * (put V U.val + (1-P))ᴴ = 1
    rw [conjTranspose_add,put_adj,conjTranspose_sub,conjTranspose_one,
      show Pᴴ = P from hp.isSelfAdjoint,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      put_mul,show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property,put_one,Matrix.mul_sub,
      Matrix.mul_one,put_right,sub_self,Matrix.sub_mul,Matrix.one_mul,put_left,
      sub_self,hp.one_sub.isIdempotentElem.eq]
    abel⟩

def spin (X : CMatrix T) : CMatrix V.space →ₗ[ℝ] CMatrix T where
  toFun Y := put V Y * X * (1-P) + (1-P) * X * put V Yᴴ
  map_add' Y Z := by
    simp only [put,conjTranspose_add,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' r Y := by
    simp only [put,conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,RingHom.id_apply]

theorem rotate_conjugate (h : Exchanges P X) (U : Frame V.space) :
    (rotate V h.proj U).val * X * (rotate V h.proj U).valᴴ = spin V X U.val := by
  have he : put V U.val * X * put V U.valᴴ = 0 := by
    rw [← put_right V U.val,← put_left V U.valᴴ,Matrix.mul_assoc _ P X,
      Matrix.mul_assoc,← Matrix.mul_assoc _ P _,h.left,Matrix.zero_mul,Matrix.mul_zero]
  change (put V U.val + (1-P)) * X * (put V U.val + (1-P))ᴴ = _
  rw [conjTranspose_add,put_adj,conjTranspose_sub,conjTranspose_one,
    show Pᴴ = P from h.proj.isSelfAdjoint,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add,he,h.right,zero_add,add_zero]
  rfl

end Part
end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
