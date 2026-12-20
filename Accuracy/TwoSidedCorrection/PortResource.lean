import Accuracy.TwoSidedCorrection.ProfileCondition
import Accuracy.TwoSidedCorrection.ProfileCost
import Accuracy.TwoSidedCorrection.PortConclusion

/-!
# The two-sided port resource, equations (82)–(88)

The constants below are absolute. The hypotheses on L therefore do not
depend on either the target dimension or the channels being queried.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Real Finset Ports Profile

noncomputable section

def profileScale : ℝ := 1 + 64 * offsetCost + endCost

theorem profileScale_ge_one : 1 ≤ profileScale := by
  rw [profileScale]
  have h₁ : 0 ≤ offsetCost := by unfold offsetCost WeylRatio.averageConstant; positivity
  have h₂ : 0 ≤ endCost := by unfold endCost WeylRatio.averageConstant; positivity
  linarith

theorem profile_error {d L : ℕ} {c : ℝ} (h : Normal L c) (hd : 0 < d) (hL : 84 ≤ L) :
    ∑ n ∈ sizes d L, totalError d n (amplitude d L c) ≤
      (profileScale * (L : ℝ)⁻¹) ^ 6 := by
  refine (total_bound h hd (by omega)).trans
    ((add_le_add (variation_bound h hL hd) (leak_bound h hL hd)).trans ?_)
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : 0 ≤ (L : ℝ)⁻¹ := by positivity
  have hu : (L : ℝ)⁻¹ ^ 13 ≤ (L : ℝ)⁻¹ ^ 6 :=
    pow_le_pow_of_le_one hp (inv_le_one_of_one_le₀ hl) (by decide)
  have he : 0 ≤ endCost := by unfold endCost WeylRatio.averageConstant; positivity
  rw [mul_pow]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu he)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := pow_le_pow_right₀ profileScale_ge_one (by decide : 1 ≤ 6)
  rw [pow_one] at hh
  exact le_trans (by unfold profileScale; linarith) hh

theorem profile_choice {d L : ℕ} (hd : 0 < d) (hL : 84 ≤ L) :
    ∃ n : ℕ, n+1 ≤ (2*d^2-d)*L ∧ ∃ w z : YoungDiagram → ℝ,
      Chosen d n w z (profileScale * (L : ℝ)⁻¹) := by
  have hl : 0 < L := by omega
  obtain ⟨c,hc⟩ := exists_normal hl
  obtain ⟨n,hn,he⟩ := choose_size hc hd hl (profile_error hc hd hL)
  obtain ⟨h₁,h₂,h₃⟩ := size_info hc hd hl hn
  exact ⟨n,h₂,_,_,condition hd h₁ (family hc hl) (family hc hl)
    (amplitude_nonneg hc) h₃ he⟩

/-- An isometric readout, both normalized states, a Hermitian correction,
and all the quantitative bounds used by the corrected programs. -/
theorem port_resource (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {L : ℕ} (hL : 84 ≤ L) (hs : profileScale * (L : ℝ)⁻¹ ≤ 1/4) :
    ∃ n : ℕ, n+1 ≤ (2 * Fintype.card T ^ 2 - Fintype.card T) * L ∧
      Nonempty (Readout T n (L : ℝ)⁻¹ profileScale) := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨n,hn,w,z,h⟩ := profile_choice (d := Fintype.card T) Fintype.card_pos hL
  exact ⟨n,hn,h.readout hs (by positivity) (inv_le_one_of_one_le₀ hl) profileScale_ge_one rfl⟩

end

end QuantumSwitch.Accuracy.TwoSided
