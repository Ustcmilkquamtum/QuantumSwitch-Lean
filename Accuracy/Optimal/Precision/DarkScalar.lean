import Accuracy.Optimal.Precision.OrderedScalar
import Accuracy.Optimal.Precision.Reduction

/-! # Comparing the three two-column charges with the target scale -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

def earlyPrice (D E H Z W : ℝ) :=
  2*D*(2*W + 2*(H*(8*E*(H+1)*(Z+1))+1) + 8*Z*E*(H+1))

theorem earlyPrice_pos {D E H Z W : ℝ} (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hH : 1 ≤ H) (hZ : 0 ≤ Z) (hW : 1 ≤ W) :
    0 ≤ earlyPrice D E H Z W := by
  unfold earlyPrice
  positivity

theorem dark_scalar {q : ℕ} (h : SlotScale q k)
    {D E H Z W : ℝ} (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hH : 1 ≤ H) (hZ : 0 ≤ Z) (hW : 1 ≤ W) :
    D/(k:ℝ)^5 * (2*((((k:ℝ)^2+q)*(W*q*k*(k+load q k)) +
      2*(H*k*load q k*((8*E*(H+1)*(Z+1))*(q*(k:ℝ)^2*load q k))+(k:ℝ)^2)) +
      4*k*(q*(Z*k*(E*(2*(H+1)*k*load q k)))))) ≤
      earlyPrice D E H Z W * scale k q := by
  have hk := h.pos
  have hL := h.pos_load
  let V := (q:ℝ)*k^3*load q k*(k+load q k)
  have he : (q:ℝ)*k^3*load q k ≤ V :=
    le_mul_of_one_le_right (by positivity) (h.one.trans (le_add_of_nonneg_left hk.le))
  have hx : ((k:ℝ)^2+q)*(W*q*k*(k+load q k)) ≤ 2*W*V := by
    refine le_trans (mul_le_mul_of_nonneg_right (show (k:ℝ)^2+q ≤ 2*q by linarith [h.pairs])
      (by positivity)) ?_
    unfold V
    rw [h.amount]
    exact le_of_eq (by ring)
  have hy : 2*(H*k*load q k*((8*E*(H+1)*(Z+1))*(q*(k:ℝ)^2*load q k))+(k:ℝ)^2) ≤
      2*(H*(8*E*(H+1)*(Z+1))+1)*V := by
    rw [mul_assoc (2:ℝ) _ V,add_mul,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine add_le_add ?_ (h.degree.trans he)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (show (q:ℝ)*k^3*load q k*load q k ≤ V from
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk.le) (by positivity)) (by positivity))
    ring
  have hz : 4*k*(q*(Z*k*(E*(2*(H+1)*k*load q k)))) ≤ 8*Z*E*(H+1)*V := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hx hy) hz) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ D/(k:ℝ)^5)).trans_eq ?_
  unfold earlyPrice V scale
  rw [h.amount]
  field_simp
  ring

end QuantumSwitch.Accuracy.Optimal.Precision
