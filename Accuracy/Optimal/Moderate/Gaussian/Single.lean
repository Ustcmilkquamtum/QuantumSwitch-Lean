import Accuracy.Optimal.Moderate.Gaussian.Tail
import Accuracy.Lower.Frame.HilbertSchmidt
import Accuracy.Lower.Frame.Mollify

/-!
# A smooth cutoff for each Gaussian factor

The raw coordinate space carries the supremum norm. An enlargement
by 4/k in that norm changes the operator norm by at most four.
-/

open Matrix QIT MeasureTheory Metric
open scoped ComplexConjugate Matrix.Norms.L2Operator NNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ}

theorem matrix_norm_le (x : Pair k → ℂ) : ‖array x‖ ≤ (k:ℝ) * ‖x‖ := by
  apply Bound.norm_le _ (by positivity)
  refine (hs_bound _).mono ?_
  rw [mul_pow]
  have hw : hsWeight (array x) = ∑ m, ‖x m‖^2 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hw]
  calc
    _ ≤ ∑ _ : Pair k, ‖x‖^2 := Finset.sum_le_sum fun m _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x m) _
    _ = _ := by simp [Pair,sq]

theorem matrix_move (x y : Pair k → ℂ) : ‖array x‖ ≤ (k:ℝ) * dist x y + ‖array y‖ := by
  rw [dist_eq_norm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (matrix_norm_le (x-y)) le_rfl)

def central (k : ℕ) := {x : Pair k → ℂ | ‖array x‖ ≤ 24 * Real.sqrt k}

theorem central_nonempty (k : ℕ) : (central k).Nonempty := by
  refine ⟨0,?_⟩
  change ‖array (0 : Pair k → ℂ)‖ ≤ _
  rw [show array (0 : Pair k → ℂ) = 0 by rfl,norm_zero]
  positivity

theorem margin [NeZero k] {x : Pair k → ℂ}
    (h : infDist x (central k) ≤ 3 * (k:ℝ)⁻¹) : ‖array x‖ ≤ 32 * Real.sqrt k := by
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
  have hp : 0 < (k:ℝ) := by linarith
  obtain ⟨y,hy,hd⟩ := (infDist_lt_iff (central_nonempty k)).mp
    (h.trans_lt (show 3 * (k:ℝ)⁻¹ < 4 * (k:ℝ)⁻¹ by
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)))
  have he := mul_le_mul_of_nonneg_left hd.le hp.le
  rw [mul_left_comm, mul_inv_cancel₀ hp.ne',mul_one] at he
  change ‖array y‖ ≤ 24 * Real.sqrt k at hy
  have hs : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk
  linarith [matrix_move x y]

structure Cut (k : ℕ) where
  f : (Pair k → ℂ) → ℝ
  regular : ContDiff ℝ 1 f
  lipschitz : LipschitzWith (k:ℝ≥0) f
  bounds : ∀ x, f x ∈ Set.Icc 0 1
  plateau : ∀ x ∈ central k, f x = 1
  support : ∀ x ∈ tsupport f, ‖array x‖ ≤ 32 * Real.sqrt k

theorem cut_exists (k : ℕ) [NeZero k] : Nonempty (Cut k) := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨f,hf,hl,hb,hp,hs⟩ := smooth_cutoff (central k) (by positivity : 0 < (k:ℝ)⁻¹)
  refine ⟨⟨f,hf,?_,hb,hp,fun x hx => margin (hs hx)⟩⟩
  have he : (⟨(k:ℝ)⁻¹⁻¹,by positivity⟩ : ℝ≥0) = (k:ℝ≥0) := by ext; simp
  rwa [he] at hl

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
