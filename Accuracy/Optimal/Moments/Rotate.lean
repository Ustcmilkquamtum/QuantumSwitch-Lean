import Accuracy.Optimal.Moments.WireCost
import Accuracy.Optimal.Moments.Transport

/-! # The exact conjugation formula for every free-index orientation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

omit [Fintype H] [DecidableEq H] in
theorem lift_sum {I : Type} (X : Register) (s : Finset I) (f : I → CMatrix H) :
    liftOp X (∑ i ∈ s, f i) = ∑ i ∈ s, liftOp X (f i) := by
  ext
  simp only [liftOp,Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

omit [Fintype H] [DecidableEq H] in
theorem lift_scale (X : Register) (z : ℂ) (T : CMatrix H) :
    liftOp X (z • T) = z • liftOp X T := Matrix.kronecker_smul _ _ _

namespace WordAct

variable (R : WordAct (Data k) H) {J G : CMatrix (Data k)}

theorem spin (h : G*J = 1) (a b : Bit) (i j : Fin k) :
    R.act J * R.unit (a,i) (b,j) * R.act G =
      ∑ c, ∑ e, ∑ r, ∑ s, (portion J c a r i * portion G b e j s) • R.unit (c,r) (e,s) := by
  have he : J * Matrix.single (a,i) (b,j) 1 * G = ∑ c, ∑ e, ∑ r, ∑ s,
      (portion J c a r i * portion G b e j s) • Matrix.single (c,r) (e,s) (1:ℂ) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.sum_apply,portion_entry,ite_and,
      ite_mul,mul_ite,Finset.sum_ite_irrel]
    fin_cases x <;> fin_cases y <;> simp
  rw [unit,R.conjugate J _ G h,mul_assoc,R.mul,mul_eq_one_comm.mp h,R.one,mul_one,he]
  simp only [map_sum,map_smul,unit]

def turned (r : Bool) (B D : CMatrix (Fin k)) : CMatrix (Fin k) :=
  if r then D else Bᵀ

def turnBack (r : Bool) (B D : CMatrix (Fin k)) : CMatrix (Fin k) :=
  if r then B else Dᵀ

theorem tower_turn (X : Register) (h : G*J = 1) (a b : Bit) (r : Bool) :
    moveThrough (R.act J) (R.act G) (R.tower X a b r) = ∑ c, ∑ e,
      wire H X (turned r (portion J c a) (portion G b e)) * R.tower X c e r *
        wire H X (turnBack r (portion J c a) (portion G b e)) := by
  apply tile_ext
  intro i j
  rw [moveThrough,tile_right,tile_left,tile_tower,← lift_mul,← lift_mul,R.spin h]
  simp only [lift_sum,lift_scale]
  rw [tile_sum (X := X) (Y := X)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tile_sum (X := X) (Y := X)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tile_sandwich]
  cases r
  · simp only [turn,turned,turnBack,Matrix.transpose_apply,tile_tower,ite_false,
      Bool.false_eq_true]
  rw [Finset.sum_comm]
  simp only [turn,turned,turnBack,tile_tower,ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem column_turn (X : Register) (h : G*J = 1) (a b : Bit) :
    moveThrough (R.act J) (R.act G) (R.column X a b) = ∑ c, ∑ e,
      twoWires H X (portion J c a)ᵀ (portion G b e) * R.column X c e := by
  apply lane_ext
  intro i
  apply lane_ext
  intro j
  rw [moveThrough,lane_mul,lane_mul,lane_left,lane_left,lane_column,← lift_mul,← lift_mul,R.spin h]
  simp only [lift_sum,lift_scale]
  rw [lane_sum (X := X) (Y := more k X),lane_sum (X := X) (Y := X)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lane_sum (X := X) (Y := more k X),lane_sum (X := X) (Y := X)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [two_apply]
  simp only [Matrix.transpose_apply,lane_column]

end WordAct

end QuantumSwitch.Accuracy.Optimal.Moments
