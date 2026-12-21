import Accuracy.Optimal.Moments.Near
import Accuracy.Optimal.Moments.PanelCost

/-! # Determinant and inverse bounds for every probe -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {k : ℕ} {ℓ : ℝ} {D : CMatrix (Data k)}

theorem probe_size (h : 1 ≤ ℓ) :
    0 < 1/(2*ℓ^2) ∧ 1/(2*ℓ^2) ≤ 1/2 ∧ 1/(2*ℓ^2) ≤ 1/ℓ^2 := by
  have hp : 0 < ℓ := by linarith
  refine ⟨by positivity,?_,?_⟩
  · gcongr
    nlinarith
  gcongr
  nlinarith [sq_nonneg ℓ]

theorem Axes.radial_damp (u : Axes k) (c : Bit) (t : ℝ) :
    u.radial c (-t) = damp (u.axis c) t := by
  rw [Axes.radial,neg_smul,← sub_eq_add_neg]
  rfl

theorem Axes.radial_inverse (u : Axes k) (c : Bit) {t : ℝ} (ht : t < 1) :
    (u.radial c (-t))⁻¹ = u.radial c (t/(1-t)) := by
  apply Matrix.inv_eq_right_inv
  rw [u.radial_mul,show -t + t/(1-t) + -t*(t/(1-t)) = 0 by
    have hi : 0 < 1-t := by linarith
    field_simp
    ring,Axes.radial,zero_smul,add_zero]

namespace Tested

theorem pd (h : Tested ℓ D) (hl : 1 ≤ ℓ) : D.PosDef := by
  obtain ⟨ha,hb,_⟩ := probe_size hl
  rcases h with ⟨u,c,rfl⟩|⟨u,c,e,hne,rfl⟩
  · rw [Axes.radial_damp]
    exact damp_posDef (u.axis_norm c).le ha.le (by linarith)
  exact u.tilt_pd _ hne

theorem det (h : Tested ℓ D) (hl : 1 ≤ ℓ) : ‖D.det‖⁻¹ ≤ 2 := by
  obtain ⟨ha,hb,_⟩ := probe_size hl
  rcases h with ⟨u,c,rfl⟩|⟨u,c,e,hne,rfl⟩
  · rw [Axes.radial_damp,damp_det,show Gaussian.lengthSq (u.axis c) = 1 from u.axis_norm c,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
      inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [u.tilt_det _ hne,norm_one,inv_one]
  norm_num

theorem inverse (h : Tested ℓ D) (hl : 1 ≤ ℓ) :
    (∃ u : Axes k, ∃ c r, 0 ≤ r ∧ r ≤ 1/ℓ^2 ∧ D⁻¹ = u.radial c r) ∨
    (∃ u : Axes k, ∃ c e, c ≠ e ∧ D⁻¹ = u.tilt c e (1/ℓ)) := by
  obtain ⟨ha,hb,_⟩ := probe_size hl
  have hc : 0 < 1 - 1/(2*ℓ^2) := by linarith
  rcases h with ⟨u,c,rfl⟩|⟨u,c,e,hne,rfl⟩
  · refine Or.inl ⟨u,c,_,div_nonneg ha.le hc.le,?_,u.radial_inverse c (by linarith)⟩
    have hp : 0 < ℓ := by linarith
    refine (div_le_div_of_nonneg_left ha.le (by norm_num : (0:ℝ) < 1/2)
      (show 1/2 ≤ 1-1/(2*ℓ^2) by linarith)).trans_eq ?_
    ring
  refine Or.inr ⟨u,e,c,Ne.symm hne,Matrix.inv_eq_right_inv ?_⟩
  simpa only [neg_neg] using u.tilt_inv (-(1/ℓ)) hne

variable [NeZero k]

theorem near (h : Tested ℓ D) (hl : 1 ≤ ℓ) : Near ℓ D := by
  obtain ⟨ha,_,hc⟩ := probe_size hl
  have hp : 0 < ℓ := by linarith
  rcases h with ⟨u,c,rfl⟩|⟨u,c,e,hne,rfl⟩
  · exact Near.radial u c hp (by rw [abs_neg,abs_of_pos ha]; exact hc)
  exact Near.tilt u hne hp (by rw [abs_neg,abs_of_pos (by positivity)])

theorem near_inv (h : Tested ℓ D) (hl : 1 ≤ ℓ) : Near ℓ D⁻¹ := by
  have hp : 0 < ℓ := by linarith
  rcases h.inverse hl with ⟨u,c,r,hr,hr',he⟩|⟨u,c,e,hne,he⟩
  · rw [he]
    exact Near.radial u c hp (by rwa [abs_of_nonneg hr])
  rw [he]
  exact Near.tilt u hne hp (by rw [abs_of_pos (by positivity)])

end Tested
end QuantumSwitch.Accuracy.Optimal.Moments
