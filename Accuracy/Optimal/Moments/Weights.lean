import Accuracy.Optimal.Moments.Update
import Accuracy.Optimal.Moments.Barrier

/-! # Charging the selected probability to the same decreasing weight -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def potentialValue (E w : ℝ) := E + w + 2

def balanceValue {I : Type} [Fintype I] [DecidableEq I] (P : CMatrix I) (m : ℕ)
    (v : I → ℂ) := potentialValue (energy (P^(m+m)) v) (weight v)

theorem scale_reserve {P : CMatrix H} (hp : Pᴴ = P) (v : X × H → ℂ) (m k : ℕ) :
    reserve P v m k ^2 ≤ 3*(weight v + energy (liftOp X P ^(m+m)) v + Real.exp (-(k:ℝ))^2) := by
  rw [even_energy (by rw [lift_adj,hp] : (liftOp X P)ᴴ = liftOp X P),
    ← mag_sq,← mag_sq,reserve,← orbit]
  nlinarith only [sq_nonneg (mag v-mag (orbit P v m)),
    sq_nonneg (mag v-Real.exp (-(k:ℝ))),sq_nonneg (mag (orbit P v m)-Real.exp (-(k:ℝ)))]

theorem normalize_cost {x δ E E' F w p d A B W Z : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ δ)
    (hp : 0 ≤ p) (hf : 0 ≤ F) (he' : d ≤ 1) (hδ : δ*d ≤ x)
    (hA : A ≤ 2*x) (hB : B ≤ δ/4)
    (hW : W^2 ≤ 3*(w+E+d)) (hZ : Z^2 ≤ 3*(p+F+d))
    (h : E' ≤ E + A * W^2 + (-δ*F + B * Z^2)) :
    potentialValue E' (w-δ*p) ≤ (1+6*x)*potentialValue E w := by
  unfold potentialValue
  linarith only [h,hd,hx,hδ,mul_le_mul_of_nonneg_right hA (sq_nonneg W),
    mul_le_mul_of_nonneg_right hB (sq_nonneg Z),mul_le_mul_of_nonneg_left hW hx,
    mul_le_mul_of_nonneg_left hZ hd,mul_nonneg hd hp,mul_nonneg hd hf,
    mul_le_mul_of_nonneg_left he' hx]

theorem discounted_error [NeZero k] {L δ : ℝ} (h : 1 ≤ L)
    (hd : δ ≤ (m:ℝ)/(k*L)) :
    δ * Real.exp (-(k:ℝ))^2 ≤ (m:ℝ)/(k^2*L) := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hl := zero_lt_one.trans_le h
  have hx : Real.exp (-(k:ℝ))^2 ≤ 1/k := by
    rw [Real.exp_neg,inv_pow,← one_div]
    exact one_div_le_one_div_of_le hk (by nlinarith [Real.add_one_le_exp (k:ℝ)])
  exact (mul_le_mul hd hx (sq_nonneg _) (by positivity)).trans_eq (by field_simp)

end QuantumSwitch.Accuracy.Optimal.Moments
