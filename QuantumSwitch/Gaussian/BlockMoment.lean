import QuantumSwitch.Gaussian.BlockTrace
import QuantumSwitch.Gaussian.BlockNorm

/-! # Trace moments and tail bound for a Gaussian column -/

open Finset Equiv Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L R : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype R] [DecidableEq R] (A : R → Matrix L L ℂ)

theorem block_moment (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (ha : ∀ i, ‖A i‖ ≤ 1) :
    (∫ x, (blockTrace A (2*Fintype.card K) x).re ∂standard ((K × R) × K)) ≤
      (Fintype.card L:ℝ) * Fintype.card K *
        (648 * Fintype.card K * Fintype.card R)^(2*Fintype.card K) := by
  let k := Fintype.card K
  let r := Fintype.card R
  let l := Fintype.card L
  have hp : 0 < 2*Fintype.card K := by positivity
  have he : (∫ x, (blockTrace A (2*k) x).re ∂standard ((K × R) × K)) =
      (∫ x, blockTrace A (2*k) x ∂standard ((K × R) × K)).re :=
    integral_re (column_integrable A K hp)
  rw [he,column_mean A K hp]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ σ : Perm (Fin (2*k)), (r:ℝ)^(2*k) * (l * loops k σ) := by
      refine sum_le_sum fun σ _ => (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ => l * loops k σ) (fun i _ => ?_)).trans_eq
        (by simp [k,r])
      rw [norm_mul,← loops_cast,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (loops_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (pair_control A ha _ _) (loops_nonneg _ _)
    _ ≤ (r:ℝ)^(2*k) * (l * (k * (648*(k:ℝ))^(2*k))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (loop_bound K)
        (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by rw [mul_pow (648*_)]; dsimp [k,r,l]; ring

end QuantumSwitch.Gaussian
