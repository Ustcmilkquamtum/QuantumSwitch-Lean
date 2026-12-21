import Accuracy.Optimal.Shared.Good.Archive
import Accuracy.Optimal.Shared.Good.Sides

/-! # Either private tape as a positive unital map on archived records -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K : ℕ} {P : Recording k K q} {d : P.live 0} {T : DoubleTape k K q}
  (Z : T.Identifies P d) (isA : Bool)

def view : CMatrix (Tape k q) →ₗ[ℝ] CMatrix P.Archive where
  toFun U := if isA then archive Z U 1 else archive Z 1 U
  map_add' U V := by
    ext i j
    cases isA <;> simp [archive,past,Iso.perm,add_mul,mul_add]
  map_smul' c U := by
    ext i j
    cases isA <;> simp [archive,past,Iso.perm] <;> ring

theorem view_one : view Z isA 1 = 1 := by
  cases isA <;> simp [view,archive,past_one]

theorem view_mono {U V : CMatrix (Tape k q)} (h : U ≤ V) :
    view Z isA U ≤ view Z isA V := by
  cases isA
  · exact Iso.left_mono (zero_le_one : 0 ≤ (1 : CMatrix (Tape k q)))
      (Iso.perm_mono (Z.live (Fin.last q)).symm
        (Iso.right_mono h (zero_le_one : 0 ≤ (1 : CMatrix T.End))))
  · simp only [view,LinearMap.coe_mk,AddHom.coe_mk,ite_true,archive,past_one]
    exact Iso.right_mono h zero_le_one

theorem view_proj {U : CMatrix (Tape k q)} (hp : IsStarProjection U) :
    IsStarProjection (view Z isA U) := by
  have he : Uᴴ = U := hp.isSelfAdjoint
  have hs : U*U = U := hp.isIdempotentElem.eq
  constructor
  · change view Z isA U * view Z isA U = _
    cases isA <;> simp only [view,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,ite_true,
      ite_false,archive,past,← Matrix.mul_kronecker_mul,Matrix.one_mul,hs,Iso.perm_mul]
  change (view Z isA U)ᴴ = _
  have h (A : CMatrix (Tape k q × T.End)) :
      (Iso.perm A (Z.live (Fin.last q)).symm (Z.live (Fin.last q)).symm)ᴴ =
        Iso.perm Aᴴ (Z.live (Fin.last q)).symm (Z.live (Fin.last q)).symm := rfl
  cases isA <;> simp only [view,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,ite_true,
    ite_false,archive,past,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,h,he]

theorem view_power {A : CMatrix (Release k)} :
    view Z isA (power q A) =
      archive Z (power q (if isA then A else 1)) (power q (if isA then 1 else A)) := by
  cases isA <;> simp [view,power_one]

def compress {X Y : Type} [Fintype Y] (M : Matrix Y X ℂ) : CMatrix Y →ₗ[ℝ] CMatrix X where
  toFun U := Iso.back M U
  map_add' U V := by simp [Iso.back,Matrix.mul_add,Matrix.add_mul]
  map_smul' c U := by simp [Iso.back,Matrix.mul_smul,Matrix.smul_mul]

end QuantumSwitch.Accuracy.Optimal.Shared.Good
