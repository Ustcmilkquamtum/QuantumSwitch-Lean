import Accuracy.Optimal.Moments.Depth

/-! # The uncompressed measurement on the physical coefficient space -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def meter (L : Layers) (n : ℕ) (x : Sample k) : CMatrix (Cloud L k n) :=
  L.measureIso x ⊗ₖ (1 : CMatrix (Tape k n))

def observed (v : Packed L k n X) (x : Sample k) :=
  liftOp X (meter L n x) *ᵥ v

omit [NeZero k] in
theorem meter_square (L : Layers) (n : ℕ) (x : Sample k) :
    (meter L n x)ᴴ * meter L n x = gauge L k n (collectiveK x) := by
  rw [meter,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,gauge_eq]
  rfl

omit [NeZero k] in
theorem lamp_on_tape (u : Axes k) (L : Layers) (n : ℕ) (c e : Bit)
    (K : CMatrix (Data k)) :
    ((mix u L n).side false).lamp c e K =
      (1 : CMatrix (L.Space (Data k))) ⊗ₖ (u.rep n).lamp c e K := by
  ext x y
  simp only [WordAct.lamp,Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  rfl

omit [NeZero k] in
theorem meter_comm (u : Axes k) (L : Layers) (n : ℕ) (c e : Bit) (x : Sample k) :
    Commute (meter L n x) (((mix u L n).side false).lamp c e (collectiveK x)) := by
  rw [lamp_on_tape]
  exact separated _ _

def shot (u : Axes k) (L : Layers) (n : ℕ) (c e : Bit) (x : Sample k) :=
  ((mix u L n).side false).lamp c e (collectiveK x)

omit [NeZero k] in
theorem read_gram (u : Axes k) (L : Layers) (n : ℕ) (X : Register) (c e : Bit)
    (x : Sample k) (m : ℕ) :
    let T := liftOp X (shot u L n c e x) ^m * liftOp X (meter L n x)
    Tᴴ*T = rawMoment (mix u L n) c e m m (gauge L k n)
      (fun _ => (1 : CMatrix X)) (collectiveK x) := by
  have hc : Commute (liftOp X (meter L n x)) (liftOp X (shot u L n c e x)) := by
    unfold Commute SemiconjBy
    rw [← lift_mul,← lift_mul,shot,(meter_comm u L n c e x).eq]
  dsimp only
  rw [← (hc.pow_right m).eq,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc ((liftOp X (meter L n x))ᴴ),lift_adj (meter L n x),
    ← lift_mul,meter_square]
  have hp (B : CMatrix (Cloud L k n)) : liftOp X B ^m = liftOp X (B^m) := by
    induction m with
    | zero => simp
    | succ r ih => rw [pow_succ,pow_succ,ih,lift_mul]
  rw [hp,lift_adj,Matrix.conjTranspose_pow,shot,WordAct.lamp_adj,
    ← lift_mul,← lift_mul,((gauge_law u L n).lamp c e (collectiveK x) |>.pow_right m).eq]
  rfl

end QuantumSwitch.Accuracy.Optimal.Moments
