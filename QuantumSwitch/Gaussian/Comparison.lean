import QuantumSwitch.Gaussian.Bilinear

/-! # Polar comparison in the paper's normalization -/

open Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

def meanOrder (ι : K ↪ K × R) : ℝ :=
  ∫ U : Pairs (K × R), ‖order0 (cols ι U.1) (cols ι U.2)‖^2 ∂law (K × R)

def gaussianOrder (K R : Type) [Fintype K] [Fintype R] [DecidableEq R] : ℝ :=
  ∫ z, ‖drawMap z‖^2 ∂doubles ((K × R) × K)

theorem order_integrable :
    Integrable (fun U : Pairs (K × R) => ‖order0 (cols ι U.1) (cols ι U.2)‖^2)
      (law (K × R)) :=
  columns_integrable ι (fun W V => ‖order0 W V‖^2) (order0_continuous.norm.pow 2)

theorem meanOrder_one : 1 ≤ meanOrder ι := by
  have h := integral_mono (integrable_const (1 : ℝ)) (order_integrable ι)
    (fun U => order_sq_lower (cols_iso ι U.1) (cols_iso ι U.2))
  simpa [meanOrder] using h

omit [Nonempty R] [DecidableEq K] in
theorem normalization (W V : StiefelArray K R) (α : ℝ) :
    (Fintype.card K : ℝ)^3 * α^4 * ‖order0 W V‖^2 =
      (Real.sqrt (Fintype.card (K × R)) * α)^4 * ‖productMap W V‖^2 := by
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  rw [order0,norm_smul,mul_pow,factor_sq,mul_pow,
    show Real.sqrt (Fintype.card (K × R)) ^ 4 = (Fintype.card (K × R):ℝ)^2 by
      rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)],
    Fintype.card_prod,Nat.cast_mul]
  field_simp

set_option maxHeartbeats 1000000 in
theorem comparison (α : ℝ)
    (h : meanRadius (K × R) K =
      ((Real.sqrt (Fintype.card (K × R)) * α : ℝ) : ℂ) • (1 : Matrix K K ℂ)) :
    (Fintype.card K:ℝ)^3 * α^4 * meanOrder ι ≤ gaussianOrder K R := by
  let f := fun z : Draw K R × Draw K R => ‖drawMap z‖^2
  have hi : Integrable f (doubles ((K × R) × K)) := draw_sq_integrable K R
  have ht := (twoPolar_preserving ι).integrable_comp_of_integrable hi
  rw [meanOrder,← integral_const_mul,gaussianOrder,← mean_twoPolar ι hi]
  refine integral_mono_ae ((order_integrable ι).const_mul _) ht.integral_prod_left ?_
  filter_upwards [ht.prod_right_ae] with U hu
  rw [normalization]
  exact weighted_sq (cols ι U.1) (cols ι U.2) hu h

theorem polar_comparison :
    ∃ α : ℝ, 0 ≤ α ∧ 1-α ≤ 1/(2*(Fintype.card R:ℝ)) ∧
      (Fintype.card K:ℝ)^3 * α^4 * meanOrder ι ≤ gaussianOrder K R := by
  obtain ⟨α,h₀,h₁,h⟩ := polar_mean (K × R) K
  refine ⟨α,h₀,h₁.trans_eq ?_,comparison ι α h⟩
  rw [Fintype.card_prod,Nat.cast_mul]
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have hr : 0 < (Fintype.card R : ℝ) := by positivity
  field_simp

end QuantumSwitch.Gaussian
