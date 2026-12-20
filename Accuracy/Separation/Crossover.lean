import Accuracy.Separation.Ratio

/-! # Draft 2, the crossover and the size of the gap in the final figure -/

noncomputable section
namespace QuantumSwitch.Accuracy.Separation

def rareScale (d ε : ℝ) := d^2 / ε^(1/4 : ℝ)
def frameScale (d ε : ℝ) := d^(4/3 : ℝ) / ε^(1/3 : ℝ)
def upperScale (d ε : ℝ) := d^2 / ε^(1/3 : ℝ)

variable {d ε : ℝ}

theorem scale_ratios (hd : 0 < d) (hε : 0 < ε) :
    upperScale d ε / rareScale d ε = ε^(-1/12 : ℝ) ∧
    upperScale d ε / frameScale d ε = d^(2/3 : ℝ) := by
  unfold upperScale frameScale rareScale
  constructor
  · rw [show (-1/12 : ℝ) = 1/4 - 1/3 by norm_num,Real.rpow_sub hε]
    field_simp
  · rw [show (2/3 : ℝ) = 2 - 4/3 by norm_num,Real.rpow_sub hd,Real.rpow_two]
    field_simp

theorem crossover (hd : 0 < d) (hε : 0 < ε) :
    (frameScale d ε ≤ rareScale d ε ↔ d^(-8 : ℝ) ≤ ε) ∧
    (rareScale d ε ≤ frameScale d ε ↔ ε ≤ d^(-8 : ℝ)) := by
  have hu : 0 < upperScale d ε := by unfold upperScale; positivity
  have hf : 0 < frameScale d ε := by unfold frameScale; positivity
  have hr : 0 < rareScale d ε := by unfold rareScale; positivity
  obtain ⟨a,b⟩ := scale_ratios hd hε
  have hc : d^(2/3 : ℝ) = (d^(-8 : ℝ))^(-1/12 : ℝ) := by
    rw [← Real.rpow_mul hd.le]
    norm_num
  constructor
  · rw [← div_le_div_iff_of_pos_left hu hr hf,a,b,hc,
      Real.rpow_le_rpow_iff_of_neg hε (by positivity) (by norm_num)]
  · rw [← div_le_div_iff_of_pos_left hu hf hr,b,a,hc,
      Real.rpow_le_rpow_iff_of_neg (by positivity) hε (by norm_num)]

theorem scale_gap (hd : 0 < d) (hε : 0 < ε) :
    upperScale d ε / max (rareScale d ε) (frameScale d ε) =
      min (ε^(-1/12 : ℝ)) (d^(2/3 : ℝ)) := by
  have hu : 0 < upperScale d ε := by unfold upperScale; positivity
  have hf : 0 < frameScale d ε := by unfold frameScale; positivity
  have hr : 0 < rareScale d ε := by unfold rareScale; positivity
  obtain ⟨a,b⟩ := scale_ratios hd hε
  rw [← a,← b]
  rcases le_total (rareScale d ε) (frameScale d ε) with h|h
  · rw [max_eq_right h,min_eq_right ((div_le_div_iff_of_pos_left hu hf hr).mpr h)]
  · rw [max_eq_left h,min_eq_left ((div_le_div_iff_of_pos_left hu hr hf).mpr h)]

theorem graph_powers (hd : 0 < d) (x : ℝ) :
    d^2 / Real.sqrt (d^(-x)) = d^(2+x/2) ∧
    upperScale d (d^(-x)) = d^(2+x/3) ∧
    rareScale d (d^(-x)) = d^(2+x/4) ∧
    frameScale d (d^(-x)) = d^(4/3+x/3) := by
  simp only [upperScale,rareScale,frameScale,Real.sqrt_eq_rpow,← Real.rpow_mul hd.le,
    ← Real.rpow_two,← Real.rpow_sub hd]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> ring

end QuantumSwitch.Accuracy.Separation
