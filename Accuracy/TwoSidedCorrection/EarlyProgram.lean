import Accuracy.TwoSidedCorrection.CutoffNorm
import Accuracy.TwoSidedCorrection.CutoffGram
import Accuracy.TwoSidedCorrection.EarlyScalar
import QuantumSwitch.Young.Bell.Isometry
import QuantumSwitch.Young.Bell.Output
import QuantumSwitch.Young.Trace

/-!
# The early program estimates on the specified first-row cutoff

The uncut estimate only requires that each individual Bell insertion be
isometric. The cutoff bound uses the spectrum of the Bell Gram operator
on the allowed shapes. The bias estimate uses the trace of the complement.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset Young Young.Bell Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {α β σ : Type} [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [Nonempty α]

theorem bell_sum_le (n : ℕ) : ‖Γ α n‖ ≤ (n : ℝ) := by
  have hb (i : Fin n) : ‖J α i * (J α i)ᴴ‖ ≤ 1 := by
    have hj := opNorm_le_one_of_isometry (J_isometry (T := α) i)
    rw [← l2_opNorm_conjTranspose (J α i)] at hj
    exact (right_contraction hj _).trans (opNorm_le_one_of_isometry (J_isometry i))
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

omit [Nonempty α] in
def firstRows (α : Type) [DecidableEq α] (n L : ℕ) [Fintype α] :=
  rowCut α n (rowLimit (Fintype.card α) L)

def earlyCut (α β σ : Type) [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (n L : ℕ) := liftCut β σ (firstRows α n L)

omit [Nonempty α] [Fintype β] [Fintype σ] in
theorem earlyCut_adjoint (L : ℕ) : (earlyCut α β σ n L)ᴴ = earlyCut α β σ n L := by
  rw [earlyCut, liftCut_adj, firstRows, rowCut_adjoint]

omit [Nonempty α] in
theorem earlyCut_square (L : ℕ) : earlyCut α β σ n L * earlyCut α β σ n L = earlyCut α β σ n L := by
  rw [earlyCut, liftCut_mul, firstRows, rowCut_square]

theorem earlyCut_le {L : ℕ} (hL : 0 < L) (hn : n = earlyCount (Fintype.card α) L)
    : ‖C n α β σ * earlyCut α β σ n L‖ ^ 2 ≤ 33 := by
  have hk : 0 < rowLimit (Fintype.card α) L := by
    have hd := Fintype.card_pos (α := α)
    unfold rowLimit
    positivity
  refine uniform_cutoff_norm _ L Fintype.card_pos hL rfl hn _ (rowCut_adjoint _ _ _) ?_
  simpa only [firstRows, rowLimit, Nat.cast_mul, Nat.cast_ofNat] using row_bound α n _ hk

theorem earlyCut_rejection {L : ℕ} (hL : 0 < L) (hn : n = earlyCount (Fintype.card α) L)
    (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) :
    (Fintype.card α : ℝ) ^ 4 * ‖(1 - earlyCut α β σ n L) * choi (Fin n) σ V‖ ≤
      (L : ℝ)⁻¹ ^ 4 :=
  cutoff_trace_tail Fintype.card_pos hL hn
    (rejected_weight V hv (firstRows α n L) (rowCut_adjoint _ _ _) (rowCut_square _ _ _))
    (row_trace α n _)

theorem early_estimator {γ : Type} [Fintype γ] [DecidableEq γ] [NeZero n]
    {L : ℕ} (hL : 0 < L) (hn : n = earlyCount (Fintype.card α) L)
    (V : Matrix β α ℂ) (hv : Vᴴ * V = 1)
    (H : Matrix (β × σ) (β × σ) ℂ) (hh : Hᴴ = H) (hH : ‖H‖ ≤ 4)
    (K : Matrix (α × σ) γ ℂ) (hk : ‖K‖ ≤ 1) {h : ℝ}
    (h₂ : let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
          ‖Kᴴ * (Wᴴ * (H * H) * W) * K‖ ≤ 2 * h) :
    let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
    let P := Wᴴ * H * W
    let J := choi (Fin n) σ V
    let M := earlyCut α β σ n L
    let B := M * raw (Fin n) α H * M
    ‖Jᴴ * B * J - P‖ ≤ 8 * (L : ℝ)⁻¹ ^ 4 ∧
      ‖squarePrep B (J * K) - squarePrep P K‖ ≤
        80 * (L : ℝ)⁻¹ ^ 4 + 6 * h * (L : ℝ)⁻¹ := by
  intro W P J M B
  have he := earlyCut_rejection (σ := σ) hL hn V hv
  have h₁ : Jᴴ * J = 1 := single_isometry (product_normalized (choi_normalized V hv))
  have hm : Jᴴ * raw (Fin n) α H * J = P := choi_mean V hv H hh
  have hw : ‖W‖ ≤ 1 := (tensor_right_norm V).trans (opNorm_le_one_of_isometry hv)
  have hp : ‖P‖ ≤ 4 := by
    have hw' : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    exact (right_contraction hw _).trans ((left_contraction hw' _).trans hH)
  have ha := raw_bound (α := α) (NeZero.pos n) (bell_sum_le _) H hH
  have hd : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hem : Mᴴ = M := earlyCut_adjoint _
  have hsq : M * M = M := earlyCut_square _
  constructor
  · rw [← hm]
    exact (outside_cutoff M _ J hem hsq (opNorm_le_one_of_isometry h₁)).trans
      (cutoff_bias_scalar hd (norm_nonneg _) he ha)
  · refine (cutoff_gram_difference M _ J P K hem hsq (raw_adjoint H hh) h₁ hm hk).trans
      (cutoff_gram_scalar hd (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hL)) (by positivity) he ha hp ?_)
    have hvb := (choi_variance (ι := Fin n) V hv H hh K).2
    rw [Fintype.card_fin] at hvb
    refine hvb.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) (by positivity)).trans ?_)
    have hn' : (n : ℝ) = (Fintype.card α : ℝ) ^ 2 * L := by exact_mod_cast hn
    rw [hn']
    exact le_of_eq (by field_simp)

end

end QuantumSwitch.Accuracy.TwoSided.Program
