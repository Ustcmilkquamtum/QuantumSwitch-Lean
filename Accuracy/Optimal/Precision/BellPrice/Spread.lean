import Accuracy.Optimal.Precision.BellReadout
import Accuracy.Optimal.Precision.Signed.PriceSpec

/-! # A directional readout with an untouched reference register -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

namespace Readout
variable {X Y : Register} {Z : Type} [Fintype Z] [DecidableEq Z]
  (J : Readout k X) (e : Y ≃ X × Z)

def extendK (z : J.labels) : Matrix (J.dest z × Z) Y ℂ :=
  Iso.perm (J.K z ⊗ₖ (1 : CMatrix Z)) (Equiv.refl _) e

theorem extendK_gram (z : J.labels) :
    (J.extendK e z)ᴴ * J.extendK e z =
      Iso.perm (((J.K z)ᴴ * J.K z) ⊗ₖ (1 : CMatrix Z)) e e := by
  rw [extendK,Iso.perm_gram,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.one_mul]

theorem extendK_total :
    ∑ z, (J.extendK e z)ᴴ * J.extendK e z ≤ 1 := by
  have h := Iso.perm_mono e (Iso.right_mono J.total (zero_le_one : (0:CMatrix Z) ≤ 1))
  rw [Matrix.one_kronecker_one] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · ext u v
    simp only [extendK_gram,Matrix.sum_apply,Iso.perm,Matrix.of_apply,
      Matrix.kroneckerMap_apply,Finset.sum_mul]
  · ext u v
    simp [Iso.perm,Matrix.one_apply]

abbrev spread : Readout k Y where
  labels := J.labels
  dest z := Register.of (J.dest z × Z)
  K := J.extendK e
  total := J.extendK_total e
  dir := J.dir
  unit := J.unit

def withRef (e : Y ≃ X × Z) (u : Fin k × Y) : Fin k × X × Z :=
  (u.1,e u.2)

theorem spread_rays :
    (J.spread e).rays = (join3 J.rays (1 : CMatrix Z)).submatrix (withRef e) (withRef e) := by
  change (∑ z, ray (J.dir z) ⊗ₖ ((J.extendK e z)ᴴ * J.extendK e z)) = _
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [rays,extendK_gram,Matrix.submatrix_apply,join3_entry,withRef,Matrix.sum_apply,
    Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,mul_assoc]

end Readout


end QuantumSwitch.Accuracy.Optimal.Precision
