import QuantumSwitch.Gaussian.Mixture
import QuantumSwitch.Gaussian.Rates

/-! # The uniform row bound for a random isometry -/

open QIT Matrix MeasureTheory Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype R] [Fintype K] [DecidableEq K]

def Controlled (W : StiefelArray K R) (b : ℝ) : Prop :=
  ∀ u, ‖mix W u‖^2 ≤ b * lengthSq u

omit [Fintype K] [DecidableEq K] in
theorem mix_continuous (u : R → ℂ) : Continuous (fun W : StiefelArray K R => mix W u) := by
  apply continuous_matrix
  intro b a
  simp only [mix_apply]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.matrix_elem _ _)

theorem controlled_closed (b : ℝ) : IsClosed {W : StiefelArray K R | Controlled W b} := by
  unfold Controlled
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le ((mix_continuous u).norm.pow 2) continuous_const

theorem controlled_blockCost [Nonempty R] {W : StiefelArray K R}
    {b : ℝ} (hw : Controlled W (b/Fintype.card R)) : blockCost W ≤ b := by
  classical
  have h (i : R) : ‖opBlock W i‖^2 ≤ b / Fintype.card R := by
    have ht := hw (Pi.single i 1)
    have he : mix W (Pi.single i 1) = opBlock W i := by
      simp [mix,Pi.single_apply,ite_smul]
    rw [he] at ht
    simpa [lengthSq,Pi.single_apply,apply_ite norm,ite_pow] using ht
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem iso_blockCost {W : StiefelArray K R} (hw : Wᴴ * W = 1) :
    blockCost W ≤ Fintype.card K := by
  refine (sum_le_sum (s := univ) fun i _ => op_sq_le (opBlock W i)).trans_eq ?_
  rw [← iso_length hw]
  simp only [lengthSq,entries,opBlock,Matrix.of_apply,Fintype.sum_prod_type]
  rw [sum_comm]

theorem good_mix [Nonempty K] [Nonempty R] (W : StiefelArray K R) (L : Matrix K K ℂ)
    (hw : ‖mixing W‖ ≤ 4 * Real.sqrt (25 * Fintype.card K))
    (hl : ‖L‖^2 ≤ 4 / Fintype.card (K × R)) :
    Controlled (W * L) (1600 / Fintype.card R) := by
  intro u
  rw [mix_mul]
  have hm := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hm
  calc
    _ ≤ (‖mix W u‖ * ‖L‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) _
    _ ≤ (4^2 * (25 * (Fintype.card K:ℝ)) * lengthSq u) * (4/Fintype.card (K × R)) := by
      rw [mul_pow]
      exact mul_le_mul ((mix_bound W u).trans (mul_le_mul_of_nonneg_right hm (lengthSq_nonneg _)))
        hl (sq_nonneg _) (by have := lengthSq_nonneg u; positivity)
    _ = _ := by
      rw [Fintype.card_prod,Nat.cast_mul]
      have hk : 0 < (Fintype.card K:ℝ) := by positivity
      have hr : 0 < (Fintype.card R:ℝ) := by positivity
      field_simp
      ring

variable [Nonempty K] [Nonempty R] [DecidableEq R] (ι : K ↪ K × R)

omit [Nonempty R] [Nonempty K] in
theorem row_bad_measurable :
    MeasurableSet {U : Frame (K × R) | ¬Controlled (cols ι U) (1600/Fintype.card R)} :=
  ((controlled_closed _).preimage (continuous_cols ι)).measurableSet.compl

theorem row_tail (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    unitaryHaarMeasure.real {U : Frame (K × R) |
      ¬Controlled (cols ι U) (1600/Fintype.card R)} ≤ 3 * Real.exp (-(Fintype.card K:ℝ)) := by
  let t := Real.sqrt (25 * Fintype.card K)
  refine le_trans (transfer ι _ (row_bad_measurable ι)
    {x | 4*t < ‖mixing (array x)‖} ?_) ?_
  · intro U x hx L he hl
    exact not_not.mpr (he.symm ▸ good_mix (array x) L (le_of_not_gt hx) hl)
  · have h₁ := mix_tail K R (show 0 ≤ t from Real.sqrt_nonneg _)
    unfold t at h₁
    rw [Real.sq_sqrt (by positivity)] at h₁
    have h' : (Fintype.card R:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
    have h₂ := h₁.trans (rate_nets (by push_cast; linarith))
    rw [Fintype.card_prod]
    exact (add_le_add h₂ (rate_radius hr)).trans_eq (by ring)

end QuantumSwitch.Gaussian
