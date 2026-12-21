import Accuracy.Optimal.Shared.Signed.Scale

/-! # Choice of the deformation parameter for all loads -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed

theorem tune {k L b : ℝ} (hk : 0 < k) (hL : 1 ≤ L) (hb : 0 < b) (hb' : b ≤ 1/2) :
    let t := b * Real.sqrt (k / (k + L))
    0 < t ∧ t ≤ 1/2 ∧ t^2 < 1 ∧ L*t^2 ≤ k ∧
      ∀ r, scale r t = (16*r/b)^4 * ((k+L)/k)^2 := by
  have hl : 0 < L := by linarith
  let t := b * Real.sqrt (k/(k+L))
  have h : 0 < t := by unfold t; positivity
  have he : t^2 = b^2 * (k/(k+L)) := by
    unfold t
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hi : t ≤ 1/2 := by
    refine le_trans ?_ hb'
    exact mul_le_of_le_one_right hb.le (Real.sqrt_le_one.mpr
      ((div_le_one (by positivity)).mpr (by linarith)))
  refine ⟨h,hi,by change t^2 < 1; nlinarith,?_,?_⟩
  · change L*t^2 ≤ k
    rw [he]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : b^2 ≤ 1) hl.le]
  intro r
  change scale r t = _
  rw [scale,div_pow,show t^4 = (t^2)^2 by ring,he]
  field_simp

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
