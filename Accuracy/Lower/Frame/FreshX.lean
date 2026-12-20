import Accuracy.Lower.Frame.RawScores

/-!
# Last transfer on a fresh X register

The matched y coordinate selects exactly one earlier block. Summing
over the independent uniform X coordinate therefore costs an extra
factor 1/k compared with retaining all blocks in the endpoint test.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S]

def atZero (d : Bit) (v : Block k R × Target k → ℂ) (p : Pair k) (u : R × Fin k) :=
  v ((p,u.1),0,d,u.2)

omit [Fintype R] in
theorem tied_X (d : Bit) (v : Block k R × Target k → ℂ) (j x : Fin k) :
    tied (seedX d v j) x = atZero d v (x,j) := by
  funext p
  simp [seedX, tied, atZero]

omit [Fintype R] in
theorem slab_X (d : Bit) (v : Block k R × Target k → ℂ) (j : Fin k) (p : Pair k) (x : Fin k) :
    slab (seedX d v j) p x = if j = x then atZero d v p else 0 := by
  funext u
  by_cases h : j = x <;> simp [seedX, slab, atZero, h]

theorem close_X (B : Matrix (S × Fin k) (R × Fin k) ℂ) (d : Bit)
    (v : Block k R × Target k → ℂ) :
    ∑ j, weight (closeRaw B *ᵥ seedX d v j) =
      ((k : ℝ)⁻¹)^2 * ∑ p, weight (B *ᵥ atZero d v p) := by
  simp only [close_score, tied_X, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem endpoint_X (B : Matrix (S × Fin k) (R × Fin k) ℂ) (d : Bit)
    (v : Block k R × Target k → ℂ) (j : Fin k) :
    weight (core false (byBlock B) *ᵥ seedX d v j) =
      ∑ p, weight (B *ᵥ atZero d v p) := by
  rw [byBlock_score]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single j]
  · rw [slab_X, ite_eq_left rfl]
  · intro x _ hx
    rw [slab_X, ite_eq_right (Ne.symm hx), Matrix.mulVec_zero, weight_zero]
  · simp

theorem fresh_X [NeZero k] (B : Matrix (S × Fin k) (R × Fin k) ℂ) (d : Bit)
    (v : Block k R × Target k → ℂ) :
    ∑ j, weight (closeRaw B *ᵥ seedX d v j) =
      ((k : ℝ)⁻¹)^3 * ∑ j, weight (core false (byBlock B) *ᵥ seedX d v j) := by
  rw [close_X]
  simp only [endpoint_X, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

end QuantumSwitch.Accuracy.Lower.Frame
