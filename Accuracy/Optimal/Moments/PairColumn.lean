import Accuracy.Optimal.Moments.PairGrid

/-! # Commutator with both scalar indices on the output -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def faceAt (T : Op H (twice k Y) X) (i j : Fin k) := lane (lane T i) j

omit [Fintype H] [DecidableEq H] in
theorem faceAt_ext {T R : Op H (twice k Y) X} (h : ∀ i j, faceAt T i j = faceAt R i j) : T = R :=
  lane_ext fun i => lane_ext (h i)

omit [Fintype H] [DecidableEq H] in
theorem faceAt_gate (A : Op H (twice k Y) X) (p : Prop) [Decidable p] (i j : Fin k) :
    faceAt (if p then A else 0) i j = if p then faceAt A i j else 0 := by split <;> rfl

omit [Fintype H] [DecidableEq H] in
theorem faceAt_sub (A B : Op H (twice k Y) X) (i j : Fin k) :
    faceAt (A-B) i j = faceAt A i j - faceAt B i j := rfl

theorem faceAt_tower (R : WordAct (Data k) H) (T : Op H (twice k X) X)
    (a b : Bit) (r : Bool) (i j : Fin k) :
    faceAt (R.tower (more k X) a b r * T) i j =
      ∑ t, liftOp X (R.unit (a,turn r i t) (b,turn r t i)) * faceAt T t j := by
  rw [faceAt,lane_combine (Y := more k X),lane_sum (Y := X)]
  exact Finset.sum_congr rfl fun _ _ => by rw [WordAct.tile_tower,lane_left]; rfl

theorem faceAt_swap (T : Op H (twice k X) X) (i j : Fin k) :
    faceAt (switchIndex (k := k) H X * T) i j = faceAt T j i := switch_apply _ _ _

namespace Couple
variable (C : Couple k H) (X : Register) (c e a b : Bit)

theorem column_comm :
    let R := C.side false
    let S := C.side true
    bracket (C.paired c e) (R.column X a b) =
      (if e = a then S.tower (more k X) c e true * R.column X c b else 0) -
      (if b = c then switchIndex (k := k) H X * (S.tower (more k X) c e false *
        (switchIndex (k := k) H X * R.column X a e)) else 0) := by
  dsimp only
  apply faceAt_ext
  intro i j
  rw [bracket,faceAt_sub,faceAt_sub,faceAt_gate,faceAt_gate,faceAt_tower,faceAt_swap,faceAt_tower]
  have hswap (t : Fin k) := faceAt_swap ((C.side false).column X a e) t i
  simp_rw [hswap]
  rw [faceAt,faceAt,lane_left,lane_left,lane_mul,lane_mul,WordAct.lane_column,factor_comm,
    C.paired_comm,factor_reduce,factor_gate,factor_gate]
  simp only [lift_sum,lift_mul,faceAt,WordAct.lane_column,turn,Bool.false_eq_true,↓reduceIte,Bool.not_false]
  congr 2
  exact Finset.sum_congr rfl fun r _ => by
    rw [← lift_mul,← lift_mul]
    exact congrArg (liftOp X) (C.independent false (a,i) (e,r) (c,j) (e,r)).eq

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
