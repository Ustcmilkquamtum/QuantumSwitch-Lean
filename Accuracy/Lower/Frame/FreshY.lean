import Accuracy.Lower.Frame.RawScores

/-!
# Last transfer on a fresh Y register

The sum of the endpoint effects on the uniform Y basis is its partial
trace. The remaining factor is the Bell test on the two middle indices.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S]

def atOne (d : Bit) (v : Block k R × Target k → ℂ) (x : Fin k) (r : R) :=
  ∑ y, v (((x,y),r),1,d,y)

omit [Fintype R] in
theorem tied_Y (d : Bit) (v : Block k R × Target k → ℂ) (j x : Fin k)
    (u : R × Fin k) :
    tied (seedY d v j) x u = if j = u.2 then atOne d v x u.1 else 0 := by
  by_cases h : j = u.2 <;> simp [seedY, tied, atOne, h]

theorem tied_Y_weight (d : Bit) (v : Block k R × Target k → ℂ) (j x : Fin k) :
    weight (tied (seedY d v j) x) = weight (atOne d v x) := by
  simp [weight, tied_Y, Fintype.sum_prod_type, apply_ite (‖·‖), ite_pow]

theorem endpoint_Y (B : Matrix (S × Fin k) (R × Fin k) ℂ) (d : Bit)
    (v : Block k R × Target k → ℂ) (x : Fin k) :
    (∑ j, weight (B *ᵥ tied (seedY d v j) x)) = weight (side B *ᵥ atOne d v x) := by
  rw [weight_prod_right (side B *ᵥ _)]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg weight
  funext y
  simp [Matrix.mulVec, dotProduct, side, Fintype.sum_prod_type, tied_Y]

theorem close_Y (B : Matrix (S × Fin k) (R × Fin k) ℂ) (d : Bit)
    (v : Block k R × Target k → ℂ) :
    ∑ j, weight (closeRaw B *ᵥ seedY d v j) =
      ((k : ℝ)⁻¹)^2 * ∑ x, weight (side B *ᵥ atOne d v x) := by
  simp only [close_score, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [endpoint_Y]

theorem bell_Y [NeZero k] [DecidableEq R] (d : Bit) (v : Block k R × Target k → ℂ) :
    ∑ j, weight (core true (bellTest k R) *ᵥ seedY d v j) =
      ∑ x, weight (atOne d v x) := by
  simp only [bell_score, tied_Y_weight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne k : (k : ℝ) ≠ 0)]

theorem fresh_Y [NeZero k] [DecidableEq R] {B : Matrix (S × Fin k) (R × Fin k) ℂ}
    (hb : Bound (k : ℝ)⁻¹ (side B)) (d : Bit) (v : Block k R × Target k → ℂ) :
    ∑ j, weight (closeRaw B *ᵥ seedY d v j) ≤
      ((k : ℝ)⁻¹)^3 * ∑ j, weight (core true (bellTest k R) *ᵥ seedY d v j) := by
  rw [close_Y, bell_Y, pow_succ _ 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hb _

end QuantumSwitch.Accuracy.Lower.Frame
