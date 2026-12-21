import Accuracy.Optimal.Moments.Paired
import Accuracy.Optimal.Moments.Rotate

/-! # Commutator with a matrix of generators -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

omit [DecidableEq H] in
theorem factor_comm (X : Register) (A B : CMatrix H) :
    liftOp X A * liftOp X B - liftOp X B * liftOp X A =
      liftOp X (A*B-B*A) := by
  rw [← lift_mul,← lift_mul]
  ext
  simp [liftOp,mul_sub]

omit [Fintype H] [DecidableEq H] in
theorem factor_reduce (X : Register) (A B : CMatrix H) :
    liftOp X (A-B) = liftOp X A - liftOp X B := by
  ext
  simp [liftOp,mul_sub]

omit [Fintype H] [DecidableEq H] in
theorem factor_gate (X : Register) (A : CMatrix H) (p : Prop) [Decidable p] :
    liftOp X (if p then A else 0) = if p then liftOp X A else 0 := by
  split
  · rfl
  ext; simp [liftOp]

section
variable (i j : Fin k)
omit [Fintype H] [DecidableEq H] in
theorem tile_sub (A B : Op H (more k Y) (more k X)) :
    tile (A-B) i j = tile A i j - tile B i j := rfl

omit [Fintype H] [DecidableEq H] in
theorem tile_gate (A : Op H (more k Y) (more k X)) (p : Prop) [Decidable p] :
    tile (if p then A else 0) i j = if p then tile A i j else 0 := by split <;> rfl
end

namespace Couple
variable (C : Couple k H) (X : Register) (s : Bool) (c e a b : Bit)

theorem grid_first :
    let R := C.side s
    let S := C.side (!s)
    bracket (C.paired c e) (R.tower X a b false) =
      (if e = a then S.tower X c e true * R.tower X c b false else 0) -
      (if b = c then R.tower X a e false * S.tower X c e true else 0) := by
  dsimp only
  apply tile_ext
  intro i j
  rw [bracket,tile_sub,tile_left,tile_right,WordAct.tile_tower,factor_comm,C.paired_comm,
    factor_reduce,factor_gate,factor_gate,tile_sub,tile_gate,tile_gate,
    tile_mul (Y := X),tile_mul (Y := X)]
  simp only [lift_sum,lift_mul,WordAct.tile_tower,turn,Bool.false_eq_true,↓reduceIte]

theorem grid_second :
    let R := C.side s
    let S := C.side (!s)
    bracket (C.paired c e) (R.tower X a b true) =
      (if e = a then R.tower X c b true * S.tower X c e false else 0) -
      (if b = c then S.tower X c e false * R.tower X a e true else 0) := by
  dsimp only
  apply tile_ext
  intro i j
  rw [bracket,tile_sub,tile_left,tile_right,WordAct.tile_tower,factor_comm,C.paired_comm,
    factor_reduce,factor_gate,factor_gate,tile_sub,tile_gate,tile_gate,
    tile_mul (Y := X),tile_mul (Y := X)]
  simp only [lift_sum,lift_mul,WordAct.tile_tower,turn,Bool.false_eq_true,↓reduceIte]
  congr 2
  · exact Finset.sum_congr rfl fun r _ => by rw [← lift_mul,← lift_mul,
      (C.independent s (c,r) (b,i) (c,r) (e,j)).eq]
  exact Finset.sum_congr rfl fun r _ => by rw [← lift_mul,← lift_mul,
    (C.independent s (a,j) (e,r) (c,i) (e,r)).eq]

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
