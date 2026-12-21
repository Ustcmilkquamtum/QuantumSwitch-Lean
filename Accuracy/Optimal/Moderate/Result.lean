import Accuracy.Optimal.Moderate.Deep.Break
import Accuracy.Optimal.Moderate.FreshBound
import Accuracy.Optimal.Moderate.Upper.Parameters

/-! # Moderate budgets for the adaptive circuit via a padded fixed schedule -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Upper

theorem estimate : ModerateEstimate := by
  refine ⟨1/10^44,1/10^200,by norm_num,by norm_num,10^150,?_⟩
  intro d k M N q ε hk hd _ he _ hq hL hU c hc
  have hn : 200 ≤ k := le_trans (by norm_num) hk
  let _ : NeZero k := ⟨by omega⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  by_contra! hε
  have E : Band k (2*q) (load q k) (load q k)⁻¹ ε := by
    refine ⟨by exact_mod_cast hk,?_,hL,hU,mul_inv_cancel₀ (by positivity),he,hε.le⟩
    rw [load]
    push_cast
    field_simp
  obtain ⟨R,D,h⟩ := E.choose
  obtain ⟨V,O,H,obs⟩ := circuit_observations hn hd hq hc D E.simulator_unit
    E.angle_pos.le E.angle_small (by norm_num : (0:ℝ) < 1/10^12) (Design.half E h)
  exact E.contradiction h.rate_bound obs

end QuantumSwitch.Accuracy.Optimal.Moderate
