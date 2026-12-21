import Accuracy.Optimal.Moderate.EnergyTrace
import Accuracy.Optimal.Moderate.RowCharge

/-! # Uniform captured-coordinate tails, including arbitrary sublists and prefixes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

open Gaussian

variable {k n : ℕ} [NeZero k] {w : Fin k → ℂ}

namespace Thresholds

variable (R : Thresholds k)

variable {C : Protocol k n} {m : ℕ}

omit [NeZero k] in
theorem height_ge (d : Bit) : k ≤ R.height d := by
  unfold height
  split
  · exact R.hfirst
  · exact R.hsecond

def cap (d : Bit) := 2048 * R.height d - 1

theorem x_bound {D : Fin n → Geometry k} (hm : m ≤ n) (d : Bit) (t : Fin n)
    (I : (R.scan C D m).Index → Finset (Fin n)) (hi : ∀ i, I i ⊆ R.sites .pass d i)
    (v : State C) :
    ∑ i, xLoss (I i) (R.cap d) ((R.scan C D m).assembled i v) ≤
      Real.exp (-(k : ℝ)) * weight v := by
  let E := R.scan C D m
  let h := 2048 * R.height d
  have hh : 0 < h := Nat.mul_pos (by norm_num) ((NeZero.pos _).trans_le (R.height_ge d))
  have hc : 0 ≤ rowFactor k h :=
    mul_nonneg (symDimension_pos (NeZero.pos k) h).le (Real.exp_pos _).le
  obtain ⟨F⟩ := rowRule_exists (Fin k) n
  refine le_trans (Finset.sum_le_sum fun i _ => row_charge F hh (I i) (E.vector i v)) ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have he (j : Fin F.size) :
      ∑ i, F.weight j * weight (paint (I i) (tint (F.sample j)) (E.vector i v)) ≤
        F.weight j * (Real.exp (6 * (1/4) * R.height d) * weight v) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (F.weight_nonneg j)
    exact (Finset.sum_le_sum fun i _ => paint_mono (hi i) _ _).trans
      (R.directional D hm d t (F.unit j).le v)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => he j) hc) ?_
  rw [← Finset.sum_mul,F.weight_sum,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (equal_split_tail (R.height_ge d)) (weight_nonneg _)

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
