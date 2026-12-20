import Accuracy.Lower.ProbeNorm

/-!
# An inductive second-moment bound for the two ordered marks

The three input vectors carry, respectively, both marks, only the earlier
mark, and no marks. Counting the unspent calls suffices to bound the final
squared norm. The expression is linear in all three squared norms and so
sums exactly over every instrument.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower
open QIT Matrix

variable {X K : Type} [Fintype X] [Fintype K]

def budget (z : ℂ) (m n : ℕ) (t b v : X → ℂ) : ℝ :=
  gain z ^ m * (weight t + n * (weight b + 3 * m * weight v))

theorem sum_budget (z : ℂ) (m n : ℕ) (t b v : K → X → ℂ) :
    ∑ k, budget z m n (t k) (b k) (v k) =
      gain z ^ m * ((∑ k, weight (t k)) +
        n * ((∑ k, weight (b k)) + 3 * m * (∑ k, weight (v k)))) := by
  simp only [budget, Finset.mul_sum, Finset.sum_add_distrib, mul_add]

theorem budget_branch {ι : Type} [Fintype ι] {A : Register} {B : ι → Register}
    (M : Instrument A B) (U : ∀ i, A × B i → Matrix (B i) A ℂ)
    (h : ∀ i, M.op i = MatrixMap.ofKraus (U i)) (z : ℂ) (m n : ℕ)
    (t b v : A → ℂ) :
    ∑ i, ∑ k, budget z m n (U i k *ᵥ t) (U i k *ᵥ b) (U i k *ᵥ v) =
      budget z m n t b v := by
  simp only [budget, Finset.sum_add_distrib, ← Finset.mul_sum,
    weight_branch M U h]

variable {R : Register}

theorem budget_first (z : ℂ) (m n : ℕ) (e : Bool) (t b v : Bit × R → ℂ) :
    ∑ r, budget z m n (memory R (tilt z) r *ᵥ t)
      (memory R (tilt z) r *ᵥ b + memory R (mark e (tilt z)) r *ᵥ v)
      (memory R (tilt z) r *ᵥ v) ≤ budget z (m + 1) n t b v := by
  rw [sum_budget, weight_query, weight_query, budget, pow_succ (gain z) m, mul_assoc (gain z ^ m) (gain z),
    Nat.cast_add,
    Nat.cast_one]
  have hl : 1 + ‖z‖ ^ 2 ≤ gain z := by unfold gain; nlinarith [sq_nonneg ‖z‖]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (gain_pos z).le _)
  have ht := mul_le_mul_of_nonneg_right hl (weight_nonneg t)
  have hv := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl (weight_nonneg v)) (by positivity : 0 ≤ 3 * (m : ℝ))
  refine (add_le_add ht (mul_le_mul_of_nonneg_left
    (add_le_add (weight_first z e b v) hv) (Nat.cast_nonneg n))).trans ?_
  exact le_of_eq (by ring)

theorem budget_last (z : ℂ) (m n : ℕ) (e : Bool) (t b v : Bit × R → ℂ) :
    ∑ r, budget z m n
      (memory R plain r *ᵥ t + memory R (mark e plain) r *ᵥ b)
      (memory R plain r *ᵥ b) (memory R plain r *ᵥ v) ≤
      budget z m (n + 1) t b v := by
  rw [sum_budget, weight_none, weight_none, budget, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (gain_pos z).le _)
  nlinarith only [weight_last e t b, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (weight_nonneg v)]

end QuantumSwitch.Accuracy.Lower
