import Accuracy.Optimal.Shared.Calibration.Mesh

/-! # Counting adjacent net points and all choices of a matrix block -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration

variable {k n j : ℕ} {c : ℝ} {s t : Finset (Cuts k n)}

def magnitude (n j : ℕ) := (30*n+10)*(j+1)

def edges (s t : Finset (Cuts k n)) : Finset (Cuts k n × Cuts k n × Fin n × Fin n) :=
  s ×ˢ t ×ˢ Finset.univ ×ˢ Finset.univ

theorem edge_count (hs : Grid c j s) (ht : Grid c (j-1) t) :
    ((edges s t).card:ℝ) ≤ Real.exp (24*n*(j+1)*k^2+2*n) := by
  have hi : (t.card:ℝ) ≤ Real.exp (12*n*(j+1)*k^2) := by
    refine ht.size.trans (Real.exp_le_exp.mpr ?_)
    gcongr
    exact Nat.sub_le _ _
  have hn : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  simp only [edges,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
  refine (mul_le_mul hs.size (mul_le_mul hi (mul_le_mul hn hn (by positivity)
    (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem edge_cost (hk : 1 ≤ k) (hs : Grid c j s) (ht : Grid c (j-1) t) :
    ((edges s t).card:ℝ) * (2 * Real.exp (-(magnitude n j:ℝ)*k^2)) ≤
      Real.exp (-4*(k:ℝ)^2) := by
  refine (mul_le_mul (edge_count hs ht) (mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp 2] : 2 ≤ Real.exp 2) (by positivity))
      (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold magnitude
  push_cast
  have h₁ : (1:ℝ) ≤ k^2 := one_le_pow₀ (by exact_mod_cast hk)
  have h₂ : 1 ≤ ((j:ℝ)+1)*k^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) j]) h₁
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg (k:ℝ))]

theorem chain_cost (hk : 1 ≤ k) :
    ((Finset.range (k+1)).card:ℝ) * Real.exp (-4*(k:ℝ)^2) ≤ 1/4 := by
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)).trans ?_
  rw [← Real.exp_add,show (k:ℝ) + -4*(k:ℝ)^2 = -(4*(k:ℝ)^2-k) by ring]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [Real.add_one_le_exp (4*(k:ℝ)^2-k)]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
