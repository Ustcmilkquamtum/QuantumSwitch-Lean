import Accuracy.TwoSidedCorrection.Generators
import Accuracy.TwoSidedCorrection.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential remainder after compression

Accuracy note, equations (95) and (109). Factoring one generator on the
left and two on the right of the power-series tail allows rectangular
norm estimates before summing. The exponent need only be bounded. It is
the factors next to the resource embeddings which supply the small powers.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq γ]

/-- The rotation is unitary both for an exact projector and for its clipped
Hermitian estimate. -/
theorem rotation_unitary (H P : Matrix α α ℂ) (hH : Hᴴ = H) (hP : Pᴴ = P) :
    NormedSpace.exp (generator H P + secondGenerator H P) ∈ unitary (Matrix α α ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix α α ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix α α ℂ)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_add,
    generator_antihermitian H P hH hP, secondGenerator_antihermitian H P hH hP, neg_add]

private def tailTerm (A : Matrix α α ℂ) (n : ℕ) : Matrix α α ℂ :=
  ((Nat.factorial (n + 3) : ℂ)⁻¹) • A ^ n

private theorem tailTerm_bound [Nonempty α] (A : Matrix α α ℂ) (n : ℕ) :
    ‖tailTerm A n‖ ≤ ‖A‖ ^ n / (Nat.factorial n : ℝ) := by
  have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 3) : ℝ) := by
    exact_mod_cast Nat.factorial_le (show n ≤ n + 3 by omega)
  have hp : 0 < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [tailTerm, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hp hfac) (norm_pow_le A n) (norm_nonneg _) (by positivity)

theorem exp_split [Nonempty α] (A : Matrix α α ℂ) :
    ∃ T : Matrix α α ℂ, ‖T‖ ≤ Real.exp ‖A‖ ∧
      NormedSpace.exp A = 1 + A + (2⁻¹ : ℂ) • (A * A) + A * T * (A * A) := by
  have hs : HasSum (fun n : ℕ => ‖A‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖A‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs' := hs.summable.of_norm_bounded (tailTerm_bound A)
  refine ⟨∑' n : ℕ, tailTerm A n, hs'.hasSum.norm_le_of_bounded hs (tailTerm_bound A), ?_⟩
  have he := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hhead : (∑ n ∈ Finset.range 3, (Nat.factorial n : ℂ)⁻¹ • A ^ n) =
      1 + A + (2⁻¹ : ℂ) • (A * A) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_two]
  rw [← he.tsum_eq, ← he.summable.sum_add_tsum_nat_add 3, hhead,
    ← hs'.tsum_mul_left, ← (hs'.mul_left A).tsum_mul_right]
  congr 1
  refine tsum_congr fun n => ?_
  rw [tailTerm, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← pow_succ', ← pow_two, ← pow_add]

/-- The Taylor estimate retains a factor on either side of the series.
If ‖L A‖ = O(t) and ‖A² R‖ = O(t²), the right side is O(t³) uniformly. -/
theorem exp_compressed_remainder [Nonempty α]
    (A : Matrix α α ℂ) (L : Matrix β α ℂ) (R : Matrix α γ ℂ) :
    ‖L * NormedSpace.exp A * R -
      (L * R + L * A * R + (2⁻¹ : ℂ) • (L * A * A * R))‖ ≤
      ‖L * A‖ * Real.exp ‖A‖ * ‖A * A * R‖ := by
  obtain ⟨T, hT, he⟩ := exp_split A
  have hr : L * NormedSpace.exp A * R -
      (L * R + L * A * R + (2⁻¹ : ℂ) • (L * A * A * R)) =
      L * A * T * (A * A * R) := by
    rw [he]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc, add_sub_cancel_left]
  rw [hr]
  exact (sandwich_opNorm_le _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hT (norm_nonneg _)) (norm_nonneg _))

end

end QuantumSwitch.Accuracy.TwoSided
