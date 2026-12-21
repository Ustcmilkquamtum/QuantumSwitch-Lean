import Accuracy.Optimal.Moments.PayRead

/-! # Absolute prices in the two norm estimates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def guardRate (A : ℝ) := 65 + exponent A
def coverPrice (A : ℝ) := 10240*A*(guardRate A)^2

theorem guard_ge (ha : 1 ≤ A) : 1 ≤ guardRate A := by
  unfold guardRate; linarith [exponent_nn ha]

theorem coverPrice_pos (ha : 1 ≤ A) : 0 < coverPrice A := by
  have hp := zero_lt_one.trans_le ha
  have hg := zero_lt_one.trans_le (guard_ge ha)
  unfold coverPrice; positivity

theorem fee_product (ha : 1 ≤ A) {U : ℝ} (hu : 1 ≤ U) :
    Real.exp (-(guardRate A*k*U)) * (overhead k * Real.exp (exponent A*k)) ≤
      Real.exp (-(k:ℝ)*U) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee_le
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hh : (64+exponent A)*k ≤ (64+exponent A)*k*U :=
    le_mul_of_one_le_right (mul_nonneg (by linarith [exponent_nn ha]) (Nat.cast_nonneg _)) hu
  unfold guardRate
  linarith only [hh]

theorem payment (ha : 1 ≤ A) (hl : 1 ≤ load q k) {U d w : ℝ} (hu : 1 ≤ U)
    (hd : d ≤ k*U) (hw : w ≤ Real.exp (-d)) :
    (8*width A (load q k))^2 *
        (2*(guardRate A*k*U)^2*w+8*Real.exp (-(guardRate A*k*U))*
          (overhead k*Real.exp (exponent A*k))) ≤
      coverPrice A * q * U^2 * Real.exp (-d) := by
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.one_le (n := k)
  have ht : 1 ≤ (guardRate A*k*U)^2 := one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (guard_ge ha) hn) hu)
  have he := (fee_product (k := k) ha hu).trans
    (Real.exp_le_exp.mpr (by linarith : -(k:ℝ)*U ≤ -d))
  have ht' := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le ht)
  calc
    _ ≤ (8*width A (load q k))^2 * (10*(guardRate A*k*U)^2*Real.exp (-d)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [ht',mul_le_mul_of_nonneg_left hw (sq_nonneg (guardRate A*k*U))]
    _ = _ := by
      rw [mul_pow,width_sq ha hl,coverPrice]
      conv_rhs => rw [← load_id (k := k) q]
      ring

end QuantumSwitch.Accuracy.Optimal.Moments
