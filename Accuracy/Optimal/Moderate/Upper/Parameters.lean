import Accuracy.Optimal.Moderate.Upper.Choice
import Accuracy.Optimal.Moderate.Upper.Estimate

/-! # Uniform numerical parameters for the moderate-budget contradiction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

theorem moderate_parameters :
    ∃ δ η T : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 1 ≤ T ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k] {ε : ℝ}, k₀ ≤ k → 0 < ε → 1 ≤ load q k →
      load q k ≤ δ*k → (load q k)^3*ε ≤ η →
    ∃ (R : Thresholds k) (H : Limits R (2*q) (load q k)⁻¹) (a : ℝ), 0 < a ∧
      H.halfPrice ε a ≤ a * (load q k)⁻¹ / 32 ∧ letterRate k H.rows ≤ T * load q k := by
  refine ⟨1/10^44,1/10^200,10^7,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,10^150,?_⟩
  intro k q _ ε hk he hL hU hε
  have hk' : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have E : Upper.Band k (2*q) (load q k) (load q k)⁻¹ ε := by
    refine ⟨by exact_mod_cast hk,?_,hL,hU,mul_inv_cancel₀ (by positivity),he,hε⟩
    rw [load]
    push_cast
    field_simp
  obtain ⟨R,H,h⟩ := E.choose
  exact ⟨R,H,1/10^12,by positivity,Upper.Design.half E h,h.rate_bound⟩

end QuantumSwitch.Accuracy.Optimal.Moderate
