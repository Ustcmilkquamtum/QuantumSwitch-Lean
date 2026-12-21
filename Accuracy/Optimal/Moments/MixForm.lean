import Accuracy.Optimal.Moments.MixNorm

/-! # Mixed scalar forms through twice the controlled order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {P : CMatrix H} {v : X × H → ℂ} {D W : ℝ}

namespace Prepared

theorem halves (h : Prepared A P v k m D W) {T : Op H X Y} {R : Op H Y X}
    (hT : Mixed A P D n a T) (hR : Mixed A P D p b R) (hn : n ≤ m) (hp : p ≤ m) :
    ‖overlap v (T *ᵥ R *ᵥ v)‖ ≤ a*b*W^2 := by
  have hd := zero_le_one.trans h.large
  rw [adjoint_pair]
  exact (mag_overlap _ _).trans ((mul_le_mul (h.mixed (hT.adj hd h.op.symm) hn) (h.mixed hR hp)
    (mag_nn _) (mul_nonneg (hT.nn hd) h.nn)).trans_eq (by ring))

theorem cut (h : Prepared A P v k m D W) {T : Op H X Y} {R : Op H Y X}
    (hT : Mixed A P D n a T) (hR : Mixed A P D p b R) (hn : n+p ≤ m+m) (hp : p ≤ m) :
    ‖overlap v (T *ᵥ R *ᵥ v)‖ ≤ a*b*W^2 := by
  have hd := zero_le_one.trans h.large
  induction hT generalizing p b with
  | id => exact h.halves (Mixed.id X) hR (Nat.zero_le _) hp
  | @power Y n a T ht ih =>
    by_cases hu : n+1 ≤ m
    · exact h.halves ht.power hR hu hp
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec (M := liftOp Y P)]
    simpa only [one_mul] using ih ((Mixed.generator Y).mul hR hd) (by omega) (by omega)
  | @letter Y U n a c T S ht hs ih =>
    by_cases hu : n+1 ≤ m
    · exact h.halves (ht.letter hs) hR hu hp
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec (M := S),mul_assoc a]
    exact ih ((Mixed.of_product hs).mul hR hd) (by omega) (by omega)
  | add _ _ ih ig =>
    rw [Matrix.add_mulVec,overlap_add_right,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ih hR hn hp) (ig hR hn hp))
  | pay _ he ih =>
    exact (ih hR hn hp).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (hR.nn hd))
      (sq_nonneg W))

theorem form (h : Prepared A P v k m D W) {T : Op H X X}
    (hT : Mixed A P D n a T) (hn : n ≤ m+m) :
    ‖overlap v (T *ᵥ v)‖ ≤ a*W^2 := by
  simpa only [Matrix.one_mulVec,mul_one] using h.cut hT (Mixed.id X) hn (Nat.zero_le m)

end Prepared

end QuantumSwitch.Accuracy.Optimal.Moments
