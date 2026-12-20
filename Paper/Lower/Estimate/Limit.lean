import Paper.Lower.Estimate.Parameters
import Paper.Lower.Estimate.Exponential

/-! # First limit at a fixed positive rank fraction -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Estimate

variable {d q r j : ℕ → ℕ} {t ε : ℝ}

theorem gram_limit (G : ℝ) (hr : Tendsto r atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t)) :
    Tendsto (fun n => gramCost G (d n) (r n)) atTop (𝓝 (1+G*t)) := by
  have h := hrd.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hr)
  rw [add_zero] at h
  exact (h.const_mul G).const_add _

theorem Subquadratic.defect_limit (h : Subquadratic d q) (O : ℝ) (ht : 0 < t)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t)) :
    Tendsto (fun n => defectCost O (d n) (r n) (q n)) atTop (𝓝 (Haar.errorConst O * t^2)) := by
  have hs := (hrd.pow 2).add ((h.degree_zero ht hrd).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hs
  exact hs.const_mul _

theorem Subquadratic.reverse_zero (h : Subquadratic d q) (t : ℝ) :
    Tendsto (fun n => reverseCost t (d n) (q n)) atTop (𝓝 0) := by
  have hr := h.ratio.const_mul (18000 * (1-t)^2 / t)
  rw [mul_zero] at hr
  exact hr.congr fun n => (mul_div_assoc _ _ _).symm

def LimitFormula (ε G O t : ℝ) : Prop :=
  (1-t)^2 * (1-2*t^2) - (1-(1-t)^2+2*ε) * (1+G*t) ≤
    70 * (t+t) * (1+G*t + Haar.errorConst O * t^2) + 2 * Haar.errorConst O * t

theorem Subquadratic.limit (h : Subquadratic d q) {G C O : ℝ} (ht : 0 < t)
    (hr : Tendsto r atTop atTop) (hj : Tendsto j atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ)/d n) atTop (𝓝 t))
    (hjr : Tendsto (fun n => (j n:ℝ)/r n) atTop (𝓝 t))
    (hf : ∀ᶠ n in atTop, Formula ε t t G C O (d n) (r n) (q n) (j n)) :
    LimitFormula ε G O t := by
  have hg := gram_limit G hr hrd
  have hm := h.defect_limit O ht hrd
  have hv := h.reverse_zero t
  have hn := h.tail_zero C ht hrd hj (compose_ratio hr hrd hjr)
  have hw := (tendsto_const_nhds (x := (1:ℝ))).sub ((hrd.pow 2).const_mul 2)
  have hx := (hw.const_mul ((1-t)^2)).sub (hg.const_mul (1-(1-t)^2+2*ε))
  have hy := (((((hjr.add_const t).const_mul 70).mul (hg.add hm)).add
    (hm.const_mul (2*t⁻¹))).add (hv.const_mul (32*t⁻¹))).add hn
  have hz := le_of_tendsto_of_tendsto hx hy hf
  rw [mul_zero,add_zero,add_zero,
    show 2*t⁻¹*(Haar.errorConst O * t^2) = 2*Haar.errorConst O*t by field_simp] at hz
  exact hz

end QuantumSwitch.Paper.Lower.Estimate
