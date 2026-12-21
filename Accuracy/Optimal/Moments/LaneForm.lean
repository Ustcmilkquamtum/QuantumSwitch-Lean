import Accuracy.Optimal.Moments.Rotate
import Accuracy.Optimal.Moments.Lamp

/-! # A block contraction for the differentiated record column -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

omit [DecidableEq H] in
theorem lane_gram (A B : Op H (more k Y) X) :
    Aᴴ * B = ∑ i, (lane (Y := Y) A i)ᴴ * lane B i := by
  ext
  simp only [lane,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Matrix.submatrix_apply,Fintype.sum_prod_type,id_eq]

omit [Fintype H] [DecidableEq H] in
theorem tile_kron (A : CMatrix (Fin k)) (B : CMatrix X) (D : CMatrix H) (a b : Fin k) :
    tile (X := X) (Y := X) ((A ⊗ₖ B) ⊗ₖ D) a b = A a b • (B ⊗ₖ D) := by
  ext
  simp [tile,mul_assoc]

theorem twice_lane (A : CMatrix (Fin k)) (B : CMatrix X) (D : CMatrix H)
    (T : Op H (twice k X) X) (a j : Fin k) :
    lane (X := X) (Y := X) (lane (Y := more k X)
      (((A ⊗ₖ ((1 : CMatrix (Fin k)) ⊗ₖ B)) ⊗ₖ D) * T) a) j =
      ∑ i, A a i • ((B ⊗ₖ D) * lane (lane T i) j) := by
  rw [lane_combine (Y := more k X),lane_sum (Y := X)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tile_kron (X := more k X),Matrix.smul_mul,lane_smul (Y := X),lane_combine (Y := X)]
  simp_rw [tile_kron (X := X)]
  simp [Matrix.one_apply,ite_smul]

theorem WordAct.contracted (R : WordAct (Data k) H) (K : CMatrix (Data k)) (c e : Bit)
    (B : CMatrix X) (D : CMatrix H) :
    let T := R.column X c e
    Tᴴ * (((corner c K ⊗ₖ ((1 : CMatrix (Fin k)) ⊗ₖ B)) ⊗ₖ D) * T) =
      ∑ i, ∑ j, liftOp X (R.glint c e K i j) * (B ⊗ₖ D) * liftOp X (R.unit (c,i) (e,j)) := by
  dsimp only
  rw [lane_gram (Y := more k X)]
  simp_rw [lane_gram (Y := X),twice_lane,WordAct.lane_column,Matrix.mul_sum,lift_adj,unit_adj,
    Matrix.mul_smul,← Matrix.mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [glint,lift_sum,lift_scale,Matrix.sum_mul,
    Matrix.smul_mul,corner,Matrix.submatrix_apply]

end QuantumSwitch.Accuracy.Optimal.Moments
