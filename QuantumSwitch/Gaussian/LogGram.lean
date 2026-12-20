import QuantumSwitch.Gaussian.LogProduct
import QuantumSwitch.Haar.Gram

/-! # The single-net proof of Supplement S3.5 for every 1 ≤ r ≤ d -/

open Matrix MeasureTheory Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian
open QuantumSwitch.Haar

def logConstant : ℝ := 16 * (logFactor + 2)

theorem logConstant_pos : 0 < logConstant := by
  have := logFactor_pos
  unfold logConstant
  positivity

theorem log_scalar {d r α x : ℝ} (hd : 0 < d) (hr : 1 ≤ r)
    (ha : 1 - α ≤ 1/(2*r)) (hm : d^3 * α^4 * x ≤ logFactor * d^2 * r + d^3) :
    0 < α ∧ x-1 ≤ (logFactor * (r/d) + 1 - α^4) / α^4 ∧
    (logFactor * (r/d) + 1 - α^4) / α^4 ≤ logConstant * (r/d + 1/r) := by
  have hp : 0 < r := by linarith
  have hh : 1/2 ≤ α := by
    have hw : 1/(2*r) ≤ 1/2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hα : 0 < α := by linarith
  have hs : 1/16 ≤ α^4 :=
    (by norm_num : (1:ℝ)/16 = (1/2:ℝ)^4).le.trans (pow_le_pow_left₀ (by norm_num) hh 4)
  refine ⟨hα,(le_div_iff₀ (by positivity : 0 < α^4)).mpr ?_,
    (div_le_iff₀ (by positivity : 0 < α^4)).mpr ?_⟩
  · have h₀ : α^4 * x ≤ 1 + logFactor * (r/d) := by
      apply le_of_mul_le_mul_left _ (pow_pos hd 3)
      rw [← mul_assoc]
      refine hm.trans_eq ?_
      field_simp
      ring
    linarith
  · have h₁ : 1 - α^4 ≤ 2 * (1/r) :=
      (fourth_loss α).trans ((mul_le_mul_of_nonneg_left ha (by norm_num)).trans_eq
        (by field_simp; ring))
    have h₂ := mul_nonneg logFactor_pos.le (show 0 ≤ 1/r by positivity)
    have h₃ : 0 ≤ r/d := by positivity
    have h₄ := logConstant_pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ logConstant * (r/d + 1/r)))
    unfold logConstant
    linarith

variable {K R : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype R] [DecidableEq R] [Nonempty R] (ι : K ↪ K × R)

theorem log_gram_polar (hk : Fintype.card R ≤ Fintype.card K) :
    let d := (Fintype.card K:ℝ)
    let r := (Fintype.card R:ℝ)
    ∃ α : ℝ, 0 < α ∧ 1-α ≤ 1/(2*r) ∧ 0 ≤ meanOrder ι - 1 ∧
      meanOrder ι - 1 ≤ (80^2 * exp 1 * (r/d) + 1 - α^4) / α^4 ∧
      (80^2 * exp 1 * (r/d) + 1 - α^4) / α^4 ≤ logConstant * (r/d + 1/r) := by
  obtain ⟨α,_,ha,hm⟩ := polar_comparison ι
  obtain ⟨hα,hl,hu⟩ := log_scalar (by positivity) (by exact_mod_cast Fintype.card_pos (α := R))
    ha (hm.trans (log_gaussian_bound hk))
  exact ⟨α,hα,ha,sub_nonneg.mpr (meanOrder_one ι),hl,hu⟩

theorem log_gram_bound (hk : Fintype.card R ≤ Fintype.card K) :
    let C := logConstant * ((Fintype.card R:ℝ)/Fintype.card K + 1/Fintype.card R)
    (∫ U : Pairs (K × R), ‖gram0 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) ∈ Set.Icc 0 C ∧
    (∫ U : Pairs (K × R), ‖gram1 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) ∈ Set.Icc 0 C := by
  rw [gram0_average,gram1_average,and_self]
  obtain ⟨_,_,_,hl,hh,hu⟩ := log_gram_polar ι hk
  exact ⟨hl,hh.trans hu⟩

end QuantumSwitch.Gaussian
