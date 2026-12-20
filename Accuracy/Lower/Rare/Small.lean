import Accuracy.Lower.Rare.Balance

/-!
# Absolute choices of the four small constants

First fix the noise and comparison parameter. The environmental ratio is
then chosen using the Haar adjoint constant. The activation coefficient
is chosen last so that both the degree and the window conditions hold.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Filter Topology

def tau : ℝ := 1 / 10^12
def noise : Probability := ⟨tau,by norm_num [tau],by norm_num [tau]⟩
def slack : ℝ := 1 / 10^60

theorem tau_pos : 0 < tau := by norm_num [tau]
theorem tau_le : tau ≤ 1/2 := by norm_num [tau]
theorem slack_pos : 0 < slack := by norm_num [slack]
theorem slack_le : slack ≤ 1 := by norm_num [slack]

def degreePrice (δ : ℝ) :=
  36*tau⁻¹ * (2 * (2 * Haar.errorConst orbitCap * (δ^2 + δ^2)))

structure Choice where
  δ : ℝ
  γ : ℝ
  hd : 0 < δ
  hd' : δ ≤ 1/8
  hg : 0 < γ
  hg' : γ ≤ slack
  price : degreePrice δ ≤ 1/16
  ratio : 66*γ/δ ≤ δ/4
  wide : 64 * (rowCap+1) * (Real.sqrt (33*γ) + 66*γ/δ) ≤ tau*δ/2

private theorem small_at_zero {f : ℝ → ℝ} {c : ℝ}
    (h : Continuous f) (hf : f 0 = 0) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ c := by
  have hx : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := h.continuousWithinAt
  rw [hf] at hx
  exact (hx.eventually (gt_mem_nhds hc)).mono fun _ h' => h'.le

theorem choice_exists : Nonempty Choice := by
  have p : ∀ᶠ δ in 𝓝[>] (0:ℝ), degreePrice δ ≤ 1/16 :=
    small_at_zero (by unfold degreePrice; fun_prop) (by simp [degreePrice]) (by norm_num)
  have q : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1/8 :=
    small_at_zero (f := id) continuous_id rfl (by norm_num)
  obtain ⟨δ,hp,hd',hd⟩ := (p.and (q.and self_mem_nhdsWithin)).exists
  change 0 < δ at hd
  have u : ∀ᶠ γ in 𝓝[>] (0:ℝ), γ ≤ slack :=
    small_at_zero (f := id) continuous_id rfl slack_pos
  have v : ∀ᶠ γ in 𝓝[>] (0:ℝ), 66*γ/δ ≤ δ/4 :=
    small_at_zero (by fun_prop) (by simp) (by positivity)
  have ht := tau_pos
  have w : ∀ᶠ γ in 𝓝[>] (0:ℝ),
      64 * (rowCap+1) * (Real.sqrt (33*γ) + 66*γ/δ) ≤ tau*δ/2 :=
    small_at_zero (by fun_prop) (by simp) (by positivity)
  obtain ⟨γ,hg',hv,hw,hg⟩ := (u.and (v.and (w.and self_mem_nhdsWithin))).exists
  exact ⟨⟨δ,γ,hd,hd',hg,hg',hp,hv,hw⟩⟩

end QuantumSwitch.Accuracy.Lower.Rare
