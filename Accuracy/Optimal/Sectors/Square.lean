import Accuracy.Optimal.Moments.LaneForm
import Accuracy.Optimal.Moments.Paired

/-! # The positive quadratic block in either orientation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable (R : WordAct (Data k) H) (c e : Bit)

/-- The order is column followed by its adjoint. Interchange c,e for the reverse block. -/
def square : CMatrix H :=
  ∑ i, ∑ j, (R.unit (c,i) (e,j))ᴴ * R.unit (c,i) (e,j)

theorem square_positive : (square R c e).PosSemidef :=
  Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_sum _ fun _ _ =>
    Matrix.posSemidef_conjTranspose_mul_self _)

theorem square_reverse :
    square R e c = ∑ i, ∑ j, R.unit (c,i) (e,j) * (R.unit (c,i) (e,j))ᴴ := by
  simp only [square,WordAct.unit_adj]
  exact Finset.sum_comm

theorem square_column (X : Register) :
    liftOp X (square R c e) = (R.column X c e)ᴴ * R.column X c e := by
  rw [lane_gram (Y := more k X)]
  simp only [square,lift_sum,lift_mul,lane_gram (Y := X),WordAct.lane_column,lift_adj]

theorem square_lift (X : Register) : (liftOp X (square R c e)).PosSemidef := by
  rw [square_column]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem square_tower (X : Register) :
    liftOp X (square R c e) =
      ∑ j, tile (X := X) (Y := X) ((R.tower X c e false)ᴴ * R.tower X c e false) j j := by
  rw [WordAct.tower_adj]
  simp only [square,lift_sum,lift_mul,tile_mul (Y := X),WordAct.tile_tower,
    turn,ite_false,Bool.false_eq_true,WordAct.unit_adj]
  rw [Finset.sum_comm]

variable {R}

theorem square_pow_commute {M : CMatrix H}
    (h : ∀ i j, Commute M (R.unit i j)) (n : ℕ) :
    Commute M ((square R c e)^n) := by
  apply Commute.pow_right
  unfold square
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  rw [WordAct.unit_adj]
  exact (h _ _).mul_right (h _ _)

theorem square_commute {M : CMatrix H} (h : ∀ i j, Commute M (R.unit i j)) :
    Commute M (square R c e) := by
  simpa only [pow_one] using square_pow_commute c e h 1

end QuantumSwitch.Accuracy.Optimal.Sectors
