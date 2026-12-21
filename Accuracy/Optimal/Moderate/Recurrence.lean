import Accuracy.Optimal.Moderate.IndexSum

/-! # The normalized expansion of an arbitrary open path -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

variable [NeZero k]
namespace Experiment

variable (E : Experiment D X Y p ε α) {j : ℕ} {l r : Pair k}

theorem scale_small (k : ℕ) [NeZero k] (w : List Bool) : ‖openScale k w‖ ≤ 1 := by
  rw [openScale,norm_pow,norm_inv,Complex.norm_natCast]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos k))

theorem scale_close (k : ℕ) (w : List Bool) :
    openScale k w * (k:ℂ)⁻¹ = closeScale k w := by
  exact (pow_succ _ (2*w.length+2)).symm

theorem scale_next (k : ℕ) (w : List Bool) (b : Bool) (α : ℝ) :
    openScale k w * (ratio k α)^2 = (α:ℂ)^2 * openScale k (b::w) := by
  simp only [openScale,List.length_cons,ratio,mul_pow]
  rw [show 2*(w.length+1)+2 = (2*w.length+2)+2 by omega,pow_add]
  ring

theorem step_gap (w : List Bool) :
    Gap (E.openValue w)
      (E.closeValue w + (α:ℂ)^2 * (E.openValue (true::w) + E.openValue (false::w)))
      ((k:ℝ)^8 * stepLeak k n (2*w.length+2)) := by
  have h := (Gap.pair fun m => Gap.pair (E.step_sum w m)).contraction (scale_small k w)
  have hh (e : ℝ) : (k:ℝ)^2 * ((k:ℝ)^2 * ((k:ℝ)^2 * ((k:ℝ)^2 * e))) = k^8*e := by ring
  rw [hh] at h
  refine h.right ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [mul_add,← mul_assoc,scale_close,← mul_assoc,scale_next k w true,openValue,openValue,
    closeValue]
  change _ + (α:ℂ)^2 * openScale k (true::w) * _ =
    _ + (α:ℂ)^2 * (openScale k (true::w) * _ + openScale k (true::w) * _)
  rw [mul_assoc ((α:ℂ)^2),mul_add (openScale k (true::w))]


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
