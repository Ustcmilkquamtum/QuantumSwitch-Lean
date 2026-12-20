import Accuracy.Lower.Ordered
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An ordered estimate with the numerical factor nine

Let d = 1 + |z|². The squared norm of the singly marked part grows
by at most d after dividing by the normalization of the current call.
The unmarked part supplies at most five times its own squared norm.
The resulting geometric sum is bounded by 5(e - 1)m < 9m.
-/

open Matrix QIT Finset
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder

def series (z : ℂ) (m : ℕ) := 5 * ∑ k ∈ range m, density z ^ k

theorem series_nonneg (z : ℂ) (m : ℕ) : 0 ≤ series z m := by
  have h := density_pos z
  unfold series
  positivity

theorem series_succ (z : ℂ) (m : ℕ) :
    series z (m+1) = series z m + 5 * density z ^ m := by
  rw [series, Finset.sum_range_succ, mul_add]
  rfl

theorem density_disk {z : ℂ} {m : ℕ} (hz : ‖z‖ ≤ (Real.sqrt m)⁻¹) :
    density z ≤ 1 + (m:ℝ)⁻¹ := by
  have he := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [inv_pow, Real.sq_sqrt (by positivity)] at he
  exact add_le_add_right he _

theorem series_disk {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : ‖z‖ ≤ (Real.sqrt m)⁻¹) :
    series z m ≤ 9 * (m:ℝ) := by
  have hp : 0 < (m:ℝ) := by positivity
  let a : ℝ := 1 + (m:ℝ)⁻¹
  have h : (∑ k ∈ range m, density z ^ k) ≤ ∑ k ∈ range m, a ^ k :=
    Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (density_pos z).le (density_disk hz) k)
  have he : (∑ k ∈ range m, a ^ k) = (a ^ m - 1) * m := by
    rw [← geom_sum_mul]
    unfold a
    rw [add_sub_cancel_left, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  rw [series]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 5)).trans ?_
  rw [he, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hh : a ^ m ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
  linarith [Real.exp_one_lt_d9]

private theorem scalar (z x y : ℂ) :
    ‖x + z * y‖ ^ 2 + ‖z * x + y‖ ^ 2 ≤
      density z * (density z * ‖x‖ ^ 2 + 5 * ‖y‖ ^ 2) := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (z * y)) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z * x) y) 2
  rw [norm_mul] at h₁ h₂
  unfold density
  nlinarith only [h₁, h₂, sq_nonneg (‖z‖ * ‖x‖ - 2*‖y‖),
    sq_nonneg (‖z‖ * ‖y‖), sq_nonneg (‖z‖^2 * ‖x‖)]

variable {R : Register}

private theorem weight_split (v : Bit × R → ℂ) :
    weight v = ∑ u, (‖v (0,u)‖ ^ 2 + ‖v (1,u)‖ ^ 2) := by
  simp only [weight, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

private theorem sum_bit (f : Bit → Bit × R → ℂ) :
    ∑ r, weight (f r) =
      ∑ u, (‖f 0 (0,u)‖ ^ 2 + ‖f 0 (1,u)‖ ^ 2 +
          (‖f 1 (0,u)‖ ^ 2 + ‖f 1 (1,u)‖ ^ 2)) := by
  simp only [weight_split, Fin.sum_univ_two, Finset.sum_add_distrib]
  ac_rfl

theorem recur (z : ℂ) (e : Bool) (b v : Bit × R → ℂ) :
    ∑ r, weight (memory R (tilt z) r *ᵥ b + memory R (mark e (tilt z)) r *ᵥ v) ≤
      density z * (density z * weight b + 5 * weight v) := by
  rw [sum_bit, weight_split, weight_split, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  cases e
  · have hy := scalar z (b (0,u)) (v (1,u))
    simp [memory_mark, memory_tilt]
    unfold density at *
    nlinarith only [hy, sq_nonneg (‖z‖ * ‖b (1,u)‖), sq_nonneg (‖z‖^2 * ‖b (1,u)‖),
      sq_nonneg ‖v (0,u)‖, sq_nonneg (‖z‖ * ‖v (0,u)‖)]
  · have hy := scalar z (b (1,u)) (v (0,u))
    simp [memory_mark, memory_tilt]
    unfold density at *
    nlinarith only [hy, sq_nonneg (‖z‖ * ‖b (0,u)‖), sq_nonneg (‖z‖^2 * ‖b (0,u)‖),
      sq_nonneg ‖v (1,u)‖, sq_nonneg (‖z‖ * ‖v (1,u)‖)]

variable {X K : Type} [Fintype X] [Fintype K]

def reserve (z : ℂ) (m n : ℕ) (t b v : X → ℂ) : ℝ :=
  density z ^ m * (weight t + n * (density z ^ m * weight b + series z m * weight v))

theorem sum_reserve (z : ℂ) (m n : ℕ) (t b v : K → X → ℂ) :
    ∑ k, reserve z m n (t k) (b k) (v k) =
      density z ^ m * ((∑ k, weight (t k)) +
        n * (density z ^ m * (∑ k, weight (b k)) + series z m * (∑ k, weight (v k)))) := by
  simp only [reserve, Finset.mul_sum, Finset.sum_add_distrib, mul_add]

theorem reserve_branch {ι : Type} [Fintype ι] {A : Register} {B : ι → Register}
    (M : Instrument A B) (U : ∀ i, A × B i → Matrix (B i) A ℂ)
    (h : ∀ i, M.op i = MatrixMap.ofKraus (U i)) (z : ℂ) (m n : ℕ)
    (t b v : A → ℂ) :
    ∑ i, ∑ k, reserve z m n (U i k *ᵥ t) (U i k *ᵥ b) (U i k *ᵥ v) =
      reserve z m n t b v := by
  simp only [reserve, Finset.sum_add_distrib, ← Finset.mul_sum, weight_branch M U h]

theorem reserve_first (z : ℂ) (m n : ℕ) (e : Bool) (t b v : Bit × R → ℂ) :
    ∑ r, reserve z m n (memory R (tilt z) r *ᵥ t)
      (memory R (tilt z) r *ᵥ b + memory R (mark e (tilt z)) r *ᵥ v)
      (memory R (tilt z) r *ᵥ v) ≤ reserve z (m + 1) n t b v := by
  rw [sum_reserve, weight_query, weight_query, reserve, pow_succ, series_succ]
  have hp := pow_nonneg (density_pos z).le m
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (recur z e b v) hp) le_rfl)
    (Nat.cast_nonneg n))) hp).trans_eq ?_
  unfold density
  ring

theorem reserve_last (z : ℂ) (m n : ℕ) (e : Bool) (t b v : Bit × R → ℂ) :
    ∑ r, reserve z m n
      (memory R plain r *ᵥ t + memory R (mark e plain) r *ᵥ b)
      (memory R plain r *ᵥ b) (memory R plain r *ᵥ v) ≤
      reserve z m (n + 1) t b v := by
  rw [sum_reserve, weight_none, weight_none, reserve, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (density_pos z).le _)
  have hp : 1 ≤ density z ^ m :=
    one_le_pow₀ (by unfold density; nlinarith [sq_nonneg ‖z‖])
  nlinarith only [weight_last e t b, mul_nonneg (series_nonneg z m) (weight_nonneg v),
    mul_le_mul_of_nonneg_right hp (weight_nonneg b)]

end QuantumSwitch.Accuracy.Lower.FirstOrder
