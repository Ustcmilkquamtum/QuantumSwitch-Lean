import Paper.Lower.Sharp.Tail
import Paper.Lower.Sharp.Signal
import Paper.Lower.Estimate.Limit
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The dimension limit at independent fixed noise and rank fraction
-/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Estimate

variable {d q r : ℕ → ℕ} {C δ : ℝ}

def required (ε η G δ : ℝ) : ℝ :=
  (1-η)^2 * (1-2*δ^2) - (1-(1-η)^2+2*ε)*(1+G*δ)

def ceiling (τ G O δ : ℝ) : ℝ :=
  70 * τ * (1 + G*δ + Haar.errorConst O*δ^2) + 2 * (Haar.errorConst O*δ^2)

theorem lower_limit (ε η G : ℝ) (hr : Tendsto r atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => lower ε η G (d n) (r n)) atTop (𝓝 (required ε η G δ)) := by
  have hg := gram_limit G hr hrd
  have hw := (tendsto_const_nhds (x := (1:ℝ))).sub ((hrd.pow 2).const_mul 2)
  exact (hw.const_mul ((1-η)^2)).sub (hg.const_mul (1-(1-η)^2+2*ε))

theorem rate_zero (h : Subquadratic d q) (ht : 0 < δ)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => rate (d n) (r n) (q n)) atTop (𝓝 0) := by
  simpa only [rate,mul_zero] using (h.degree_zero ht hrd).const_mul (Haar.bernC ^ 2)

theorem upper_limit (h : Subquadratic d q) (η τ G O : ℝ) (hc : 0 ≤ C)
    (ht : 0 < δ) (hr : Tendsto r atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => upper η τ G C O (d n) (r n) (q n) (window C (d n) (r n) (q n)))
      atTop (𝓝 (ceiling τ G O δ)) := by
  have hg := gram_limit G hr hrd
  have hm := h.defect_limit O ht hrd
  have hv := h.reverse_zero η
  have hk := rate_zero h ht hrd
  have hn := tail_zero h hc ht hrd
  have hw := window_ratio h hc ht hrd
  have hx := (((hw.add_const τ).add hk).const_mul 70).mul (hg.add hm)
  have hy := (hv.const_mul (32*τ⁻¹)).add ((hk.const_mul 2).mul_const O)
  have hz := ((hx.add (hm.const_mul 2)).add hy).add hn
  simp only [zero_add,add_zero,mul_zero,zero_mul] at hz
  exact hz

theorem interval_limits {a b f : ℕ → ℝ} {l u : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) (hb : Tendsto b atTop (𝓝 u))
    (h : ∀ᶠ n in atTop, a n ≤ f n ∧ f n ≤ b n) :
    l ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ u := by
  have h₁ : a ≤ᶠ[atTop] f := h.mono fun _ hx => hx.1
  have h₂ : f ≤ᶠ[atTop] b := h.mono fun _ hx => hx.2
  have hu := hb.isBoundedUnder_le.mono_le h₂
  have hl := ha.isBoundedUnder_ge.mono_ge h₁
  refine ⟨?_,liminf_le_limsup hu hl,?_⟩
  · rw [← ha.liminf_eq]
    exact liminf_le_liminf h₁ ha.isBoundedUnder_ge hu.isCoboundedUnder_ge
  · rw [← hb.limsup_eq]
    exact limsup_le_limsup h₂ hl.isCoboundedUnder_le hb.isBoundedUnder_le

end QuantumSwitch.Paper.Lower.Sharp
