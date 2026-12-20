import QuantumSwitch.Gaussian.ProductMoment
import QuantumSwitch.Haar.SwapTwirl

/-! # Supplement S3.5. Gram matrices of the two Kraus-product orders -/

open MeasureTheory Matrix QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

def gramConstant : ℝ := 16 * (gramFactor + 2)

theorem gramConstant_pos : 0 < gramConstant := by
  have := gramFactor_pos
  unfold gramConstant
  positivity

theorem fourth_loss (α : ℝ) : 1 - α^4 ≤ 4*(1-α) := by
  have h := mul_nonneg (sq_nonneg (α-1)) (add_nonneg (sq_nonneg (α+1)) (by norm_num : (0:ℝ) ≤ 2))
  linarith

theorem gram_scalar {d r α x : ℝ} (hd : 0 < d) (hr : 1 ≤ r) (hx : 1 ≤ x)
    (ha : 1 - α ≤ 1/(2*r)) (hm : d^3 * α^4 * x ≤ gramFactor * d^2 * r + d^3) :
    x ≤ 1 + gramConstant * (r/d + 1/r) := by
  have hp : 0 < r := by linarith
  have hh : 1/2 ≤ α := by
    have hw : 1/(2*r) ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    linarith
  have h₁ : 1/16 ≤ α^4 := by
    exact (by norm_num : (1:ℝ)/16 = (1/2:ℝ)^4).le.trans
      (pow_le_pow_left₀ (by norm_num) hh 4)
  have h₂ : α^4 * x ≤ 1 + gramFactor * (r/d) := by
    apply le_of_mul_le_mul_left _ (pow_pos hd 3)
    rw [← mul_assoc]
    refine hm.trans_eq ?_
    field_simp
    ring
  have h₃ : 1 - α^4 ≤ 2 * (1/r) :=
    (fourth_loss α).trans ((mul_le_mul_of_nonneg_left ha (by norm_num)).trans_eq
      (by field_simp; ring))
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx)
  have h₅ := mul_nonneg gramFactor_pos.le (show 0 ≤ 1/r by positivity)
  have h₆ : 0 ≤ r/d := by positivity
  unfold gramConstant
  linarith

variable {K R : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype R] [DecidableEq R] [Nonempty R] (ι : K ↪ K × R)

theorem gram_order (hk : Fintype.card R ≤ Fintype.card K) :
    meanOrder ι ≤ 1 + gramConstant * ((Fintype.card R:ℝ)/Fintype.card K + 1/Fintype.card R) := by
  obtain ⟨α,_,ha,hm⟩ := polar_comparison ι
  exact gram_scalar (by positivity) (by exact_mod_cast Fintype.card_pos (α := R))
    (meanOrder_one ι) ha (hm.trans (gaussian_bound K R hk))

theorem gram0_average :
    (∫ U : Pairs (K × R), ‖gram0 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) =
      meanOrder ι - 1 := by
  simp only [gram0,gram_norm]
  rw [integral_sub (order_integrable ι) (integrable_const _)]
  simp [meanOrder]

theorem gram1_average :
    (∫ U : Pairs (K × R), ‖gram1 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) =
      meanOrder ι - 1 := by
  rw [← integral_prod_swap,← gram0_average ι]
  simp only [gram1,gram0,gram_norm,order1_norm,Prod.fst_swap,Prod.snd_swap]

theorem gram_bound (hk : Fintype.card R ≤ Fintype.card K) :
    let C := gramConstant * ((Fintype.card R:ℝ)/Fintype.card K + 1/Fintype.card R)
    (∫ U : Pairs (K × R), ‖gram0 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) ∈ Set.Icc 0 C ∧
    (∫ U : Pairs (K × R), ‖gram1 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) ∈ Set.Icc 0 C := by
  rw [gram0_average,gram1_average,and_self]
  exact ⟨sub_nonneg.mpr (meanOrder_one ι),by linarith [gram_order ι hk]⟩

end QuantumSwitch.Haar
