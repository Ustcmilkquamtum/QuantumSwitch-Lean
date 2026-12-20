import QuantumSwitch.Haar.Constants

/-!
# Scaled derivative estimates

The two estimates use the same degree budget. The list index can record
classical flags, branch amplitudes and individual environment coordinates.
-/

open QIT Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {I K R : Type} [Fintype I]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R] [Nonempty R]
  {ι : K ↪ K × R} {n m : I → ℕ} {F : I → Coeffs K R} {B C : ℝ} {N M : ℕ}

theorem mean_order0 (h : OrbitBounds ι C) :
    (∫ X : Pairs (K × R), ‖order0 (cols ι X.1) (cols ι X.2)‖^2 ∂law (K × R)) ≤ C := by
  refine le_trans ?_ h.paired
  rw [← factor_sq,meanCap,← integral_const_mul]
  refine integral_mono
    (columns_integrable ι (fun W V => ‖order0 W V‖^2) (order0_continuous.norm.pow 2))
    ((columns_integrable ι cap cap_continuous).const_mul _) (fun X => ?_)
  rw [order0,norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (by simpa using cap_lower (cols ι X.1) (cols ι X.2) (1,1)) (sq_nonneg _)

theorem card_gap (K R : Type) [Fintype K] [Nonempty K] [Fintype R]
    (hr : 2 ≤ Fintype.card R) : Fintype.card K < Fintype.card (K × R) := by
  rw [Fintype.card_prod]
  have ha : 0 < Fintype.card K := Fintype.card_pos
  nlinarith

theorem degreeCost_comm (D N M : ℕ) : degreeCost D M N = degreeCost D N M := by
  unfold degreeCost
  rw [add_comm (M:ℝ),mul_comm (M:ℝ)]

theorem control0 (h : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R) (hB : 0 ≤ B)
    (hf : ∀ t a b, BiHom (n t) (m t) (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B)
    (hn : ∀ i, n i ≤ N) (hm : ∀ i, m i ≤ M) :
    (∫ X : Pairs (K × R), ∑ t, ∑ i, ∑ j,
      ‖factor K R * defect0 (F t) (cols ι X.1) (cols ι X.2) i j‖^2 ∂law (K × R)) ≤
      errorConst C * B * (((Fintype.card R:ℝ)/Fintype.card K)^2 +
        degreeCost (Fintype.card (K × R)) N M ^ 2) := by
  simp_rw [norm_mul,mul_pow,← Finset.mul_sum]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (forward_error ι (card_gap K R hr) hf hb hn hm)
    (sq_nonneg _)).trans (h.scale hr hB _ _)

theorem control1 (h : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R) (hB : 0 ≤ B)
    (hf : ∀ t a b, BiHom (n t) (m t) (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B)
    (hn : ∀ i, n i ≤ N) (hm : ∀ i, m i ≤ M) :
    (∫ X : Pairs (K × R), ∑ t, ∑ i, ∑ j,
      ‖factor K R * defect1 (F t) (cols ι X.1) (cols ι X.2) i j‖^2 ∂law (K × R)) ≤
      errorConst C * B * (((Fintype.card R:ℝ)/Fintype.card K)^2 +
        degreeCost (Fintype.card (K × R)) N M ^ 2) := by
  simp_rw [norm_mul,mul_pow,← Finset.mul_sum]
  rw [integral_const_mul]
  rw [← degreeCost_comm (Fintype.card (K × R)) N M]
  exact (mul_le_mul_of_nonneg_left (backward_error ι (card_gap K R hr) hf hb hn hm)
    (sq_nonneg _)).trans (h.scale hr hB _ _)

end QuantumSwitch.Haar
