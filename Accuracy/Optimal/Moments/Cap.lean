import Accuracy.Optimal.Moments.InsertPrice
import Accuracy.Optimal.Moments.WordControl

/-! # Absorbing the diagonal contribution uniformly in the moment order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k m n l : ℕ} {ℓ : ℝ}

def cap (k : ℕ) (ℓ : ℝ) (m n l : ℕ) (A B : ℝ) :=
  (2*sizeScale k ℓ)^m * (2*sizeScale k ℓ)^n * insertPrice k ℓ^l * A * B

variable {A B : ℝ}

theorem cap_swap : cap k ℓ m n l A B = cap k ℓ n m l B A := by unfold cap; ring

theorem cap_add (ha : 0 ≤ A) (hb : 0 ≤ B) (h : 2*(m:ℝ) ≤ k) :
    m * cap k ℓ (m-1) n (l+1) (k*ℓ*A) (k*ℓ*B) +
      cap k ℓ m n l A (sizeScale k ℓ*B) ≤ cap k ℓ m (n+1) l A B := by
  have hp : 0 ≤ sizeScale k ℓ := by unfold sizeScale; positivity
  have hg := insertPrice_nn k ℓ
  cases m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add,cap,pow_zero,one_mul,pow_succ]
    linarith only [show 0 ≤ (2*sizeScale k ℓ)^n * insertPrice k ℓ ^l * A * (sizeScale k ℓ *B)
      by positivity]
  | succ m =>
    simp only [cap,Nat.add_sub_cancel,pow_succ]
    have ht : ((m+1:ℕ):ℝ) * (k*ℓ)^2 * insertPrice k ℓ ≤ 2*sizeScale k ℓ^2 := by
      have hm : ((m+1:ℕ):ℝ) ≤ (k:ℝ)/2 := by linarith
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg ((k:ℝ)*ℓ)))
        hg).trans_eq ?_
      unfold insertPrice sizeScale
      ring
    have hb' : 0 ≤ (2*sizeScale k ℓ)^m * (2*sizeScale k ℓ)^n * insertPrice k ℓ ^l * A * B :=
      by positivity
    linarith only [mul_le_mul_of_nonneg_right ht hb']

end QuantumSwitch.Accuracy.Optimal.Moments
