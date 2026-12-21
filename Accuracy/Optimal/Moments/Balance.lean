import Accuracy.Optimal.Moments.PairCharge
import Accuracy.Optimal.Moments.Joint
import Accuracy.Optimal.Moments.MixForm

/-! # Interference on the paired generator arrays -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

omit [DecidableEq H] in
theorem bracket_scale (G : CMatrix H) (R : Op H Y X) (z : ℂ) :
    bracket (z • G) R = z • bracket G R := by
  rw [bracket,lift_scale,lift_scale,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,bracket]

omit [DecidableEq H] in
theorem bracket_sum (G J : CMatrix H) (R : Op H Y X) :
    bracket (G+J) R = bracket G R + bracket J R := by
  have hl (X : Register) : liftOp X (G+J) = liftOp X G + liftOp X J :=
    Matrix.kronecker_add _ _ _
  rw [bracket,hl,hl,Matrix.mul_add,Matrix.add_mul,bracket,bracket]
  abel

def sizeScale (k : ℕ) (ℓ : ℝ) := (k:ℝ)^2*ℓ^2

theorem sizeScale_pos [NeZero k] (hl : 1 ≤ ℓ) : 0 < sizeScale k ℓ := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have h : 0 < ℓ := by linarith
  unfold sizeScale; positivity

theorem price_balance [NeZero k] (hl : 1 ≤ ℓ) (ha : 0 ≤ a) {z : ℂ}
    (hz : ‖z‖ ≤ 1/sizeScale k ℓ) :
    ‖z‖*(2*(k*ℓ^2*a)) + ‖conj z‖*(2*(k*ℓ^2*a)) ≤ 8/(k:ℝ)*a := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have h : 0 < ℓ := by linarith
  rw [Complex.norm_conj]
  have he := mul_le_mul_of_nonneg_right hz (show 0 ≤ 2*(k*ℓ^2*a) by positivity)
  refine (add_le_add he he).trans ?_
  unfold sizeScale
  field_simp
  nlinarith

theorem Couple.interference [NeZero k] (C : Couple k H) (hl : 1 ≤ ℓ) {c e : Bit}
    (h : c ≠ e) {z : ℂ} (hz : ‖z‖ ≤ 1/sizeScale k ℓ) :
    Interference (C.alphabet hl) k (C.balanced c e z) where
  symm := C.balanced_adj _ _ _
  comm := by
    intro X Y a T hT
    rw [balanced,bracket_sum,bracket_scale,bracket_scale]
    exact (((C.charge hl h hT).scale z).plus
      ((C.charge hl (Ne.symm h) hT).scale (conj z))).enlarge
        (price_balance hl ((C.alphabet hl).pos hT) hz)

end QuantumSwitch.Accuracy.Optimal.Moments
