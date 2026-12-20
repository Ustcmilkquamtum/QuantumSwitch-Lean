import Accuracy.Lower.Frame.GaussianScore

/-!
# Uniform cost of the two horizontal scores

The entrywise bound on the scaled derivative already suffices for
the Hilbert–Schmidt estimate in this dimension. The trace term uses
the uniform lower singular value of the active block.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Gaussian

def gaussianCost : ℝ := 2 * (256^2 + 1024^2)

theorem gaussianCost_pos : 0 < gaussianCost := by norm_num [gaussianCost]

namespace Cutoff

variable {h k : ℕ} [NeZero k] (c : Cutoff h k)

theorem gradient_entry_bound (x : Sample h k) (i : Pair k) (p : Pair h) :
    ‖c.gradient x i p‖ ≤ 1024 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  rw [gradient,Matrix.of_apply,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (scale_pos k)]
  refine (mul_le_mul_of_nonneg_left (c.slope (p,i) x)
    (inv_nonneg.mpr (scale_pos k).le)).trans (le_of_eq ?_)
  rw [scale,inv_inv]
  field_simp
  norm_num

theorem gradient_bound (hk : h ≤ k) (x : Sample h k) :
    Bound (1024^2 * (k : ℝ)^4) (c.gradient x) := by
  apply (hs_bound _).mono
  refine (hs_of_entries (c.gradient_entry_bound x)).trans ?_
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have hk' : (h : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (k:ℝ)*k*(k*k*1024^2) := by gcongr
    _ = _ := by ring

omit [NeZero k] in
theorem coefficient_bound (hk : h ≤ k) {x : Sample h k} (hx : FullRows (sampled x)) :
    ‖c.weightC x * (nullProjector (sampled x)).trace‖ ≤ (k:ℝ)^2 := by
  have hk' : (h : ℝ)^2 ≤ (k:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hk 2
  have he : (nullProjector (sampled x)).trace = (((k:ℝ)^2-(h:ℝ)^2) : ℝ) := by
    rw [active_trace hk hx,active_card]
    push_cast
    rfl
  rw [weightC,norm_mul,he,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (c.bounds x).1,abs_of_nonneg (sub_nonneg.mpr hk')]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hk') (c.bounds x).2).trans
    (sub_le_self _ (sq_nonneg _))

theorem cost_bound (hk : h ≤ k) (x : Sample h k) :
    Bound (gaussianCost * k^4) (c.score x) := by
  by_cases hx : x ∈ tsupport c.w
  · have hr := (c.support hx).2.1
    have hc := hr.inverse_bound.scalar (c.weightC x * (nullProjector (sampled x)).trace)
    have he : Bound (256^2 * (k:ℝ)^4)
        ((c.weightC x * (nullProjector (sampled x)).trace) • rightInverse (sampled x)) := by
      apply hc.mono
      calc
        _ ≤ ((k:ℝ)^2)^2 * 256^2 := by gcongr; exact c.coefficient_bound hk hr.full
        _ = _ := by ring
    have hd := (c.gradient_bound hk x).comp hr.full.bound (by norm_num)
    exact (he.sub hd).mono (le_of_eq (by unfold gaussianCost; ring))
  · rw [c.score_off hx]
    intro v
    rw [Matrix.zero_mulVec,show weight (0 : Pair k → ℂ) = 0 by simp [weight]]
    exact mul_nonneg (mul_nonneg gaussianCost_pos.le (by positivity)) (weight_nonneg _)

end Cutoff
end QuantumSwitch.Accuracy.Lower.Frame
