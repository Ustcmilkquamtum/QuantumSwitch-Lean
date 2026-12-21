import Accuracy.Optimal.Shared.Mixed.Chart
import Accuracy.Optimal.Shared.Mean

/-!
# The Haar Gram factor commutes with every generator

Integration by parts supplies the commutation even when the presentation
has exact linear relations. In particular no Gram inverse is used.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ} (P : Chart E n)

def point (V : Haar.Frame E) : CMatrix P.R :=
  Matrix.of fun x y => conj (P.base x V) * P.base y V

theorem point_nonneg (V : Haar.Frame E) : 0 ≤ P.point V := by
  let v := fun x => P.base x V
  have h := (Matrix.posSemidef_vecMulVec_self_star (star v)).nonneg
  rw [star_star] at h
  exact h

theorem point_int : intMat unitaryHaarMeasure P.point := by
  intro x y
  exact Haar.integrable (((P.regular x).continuous.star).mul (P.regular y).continuous)

def gram := meanMat unitaryHaarMeasure P.point

theorem gram_nonneg : 0 ≤ P.gram := meanMat_nonneg P.point_int P.point_nonneg

theorem point_right (i j : E) (x y : P.R) (V : Haar.Frame E) :
    (P.point V * P.gen i j) x y = conj (P.base x V) * Haar.D i j (P.base y) V := by
  simp only [Matrix.mul_apply,point,Matrix.of_apply,P.deriv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem point_left (i j : E) (x y : P.R) (V : Haar.Frame E) :
    (P.gen i j * P.point V) x y = conj (Haar.D j i (P.base x) V) * P.base y V := by
  have he := congrArg (starRingEnd ℂ) (P.point_right j i y x V)
  change (P.point V * P.gen j i)ᴴ x y = _ at he
  rw [conjTranspose_mul,P.adj,
    (P.point_nonneg V).posSemidef.isHermitian.eq,map_mul,starRingEnd_self_apply,mul_comm] at he
  exact he

theorem gram_commute (i j : E) : Commute P.gram (P.gen i j) := by
  change P.gram * P.gen i j = P.gen i j * P.gram
  rw [gram,← meanMat_right P.point_int,← meanMat_left P.point_int]
  ext x y
  simp only [meanMat_apply,P.point_right,P.point_left]
  exact Haar.D_adjoint i j (P.regular x) (P.regular y)

theorem root_commute (i j : E) : Commute (CFC.sqrt P.gram) (P.gen i j) := by
  rw [CFC.sqrt_eq_cfc]
  exact (P.gram_commute i j).cfc_nnreal _

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
