import Accuracy.Lower.Rare.Small

/-!
# The integrated inequality excludes an error below a fixed multiple of p⁴

Each term on the right is estimated separately in units of p².
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

variable {k n r m j : ℕ} {P : Probability} {ε : ℝ}

structure Tails (k n r m j : ℕ) (P : Probability) : Prop where
  trim : ((4:ℝ)⁻¹)^m ≤ slack * P.p^2
  reverse : (n:ℝ)^2 * (1/2:ℝ)^k ≤ slack * P.p^2
  window : (1+(n:ℝ)/r)^2 * ((n:ℝ)^2 * lostTerm k j) ≤ slack * P.p^2

theorem gap_signal (hr : (r:ℝ)/k ≤ 1/8) :
    P.p^2 * (1/2) ≤ P.p^2 * (1-noise.p)^2 * (1-2*((r:ℝ)/k)^2) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  norm_num [noise,tau]
  linarith only [hs]

theorem small_error (he : ε ≤ slack^2 * P.p^4) :
    ε ≤ slack * P.p^2 := by
  have hp : P.p^2 ≤ 1 := by nlinarith [P.nonneg,P.le_one]
  have h : slack * P.p^2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) slack_le).trans hp
  have h' : 0 ≤ slack * P.p^2 := mul_nonneg slack_pos.le (sq_nonneg _)
  nlinarith only [he,mul_le_mul_of_nonneg_left h h']

theorem small_root (he : ε ≤ slack^2 * P.p^4) :
    Real.sqrt ε ≤ slack * P.p^2 := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨mul_nonneg slack_pos.le (sq_nonneg _),he.trans_eq (by ring)⟩

theorem gap_expense (he : ε ≤ slack^2 * P.p^4) (ht : Tails k n r m j P) :
    (1 + 2*orbitCap) * expenseCost m P noise tau ε ≤ P.p^2 / 16 := by
  have hs := small_error he
  have hu := ht.trim
  unfold expenseCost
  norm_num [noise,tau,orbitCap,slack] at hs hu ⊢
  linarith only [hs,hu,sq_nonneg P.p]

theorem gap_degree (S : Choice) (hr : (r:ℝ)/k ≤ S.δ)
    (hd : Haar.degreeCost (k*r) m m ≤ S.δ) :
    36*tau⁻¹ * (2 * (adjointCost orbitCap k r m * P.p^2)) ≤ P.p^2 / 16 := by
  have hc := Haar.errorConst_pos (show 0 ≤ orbitCap by norm_num [orbitCap])
  have ht := tau_pos
  have hz : 0 ≤ Haar.degreeCost (k*r) m m := by unfold Haar.degreeCost; positivity
  unfold adjointCost
  rw [← mul_assoc 2 _ (P.p^2),← mul_assoc _ _ (P.p^2)]
  have h : 36*tau⁻¹ * (2 * (2 * Haar.errorConst orbitCap *
      (((r:ℝ)/k)^2 + Haar.degreeCost (k*r) m m ^ 2))) ≤ degreePrice S.δ := by
    unfold degreePrice
    gcongr
  exact (mul_le_mul_of_nonneg_right (h.trans S.price) (sq_nonneg _)).trans_eq (by ring)

theorem gap_reverse (he : ε ≤ slack^2 * P.p^4) (ht : Tails k n r m j P)
    (hm : (m:ℝ)/(k:ℝ)^2 ≤ 33*slack) :
    reverseCost noise tau * (2 * reverseTerm k n m P ε) ≤ P.p^2 / 16 := by
  have hr := ht.reverse
  have hs := small_root he
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg P.p)
  norm_num [reverseCost,noise,tau,rate,reverseTerm,reverseCap,slack] at hr hs h ⊢
  linarith only [hr,hs,h,sq_nonneg P.p]

theorem gap_window (ht : Tails k n r m j P) :
    residualCost n r noise * ((n:ℝ)^2 * lostTerm k j) ≤ P.p^2 / 16 := by
  have h := mul_le_mul_of_nonneg_left ht.window (show 0 ≤ 8 * rate noise ^ 2 by positivity)
  unfold residualCost
  rw [mul_right_comm 8, mul_assoc]
  refine h.trans ?_
  norm_num [noise,tau,rate,slack]
  linarith only [sq_nonneg P.p]

theorem no_balance (S : Choice) (hp : 0 < P.p) (he : ε ≤ slack^2 * P.p^4)
    (hr : (r:ℝ)/k ≤ S.δ) (hd : Haar.degreeCost (k*r) m m ≤ S.δ)
    (ht : Tails k n r m j P) (hm : (m:ℝ)/(k:ℝ)^2 ≤ 33*slack) :
    ¬ Balance k n r m j P noise tau ε := by
  intro h
  have hs := (gap_signal (hr.trans S.hd')).trans h
  have hu := add_le_add (add_le_add (add_le_add (gap_expense he ht) (gap_degree (P := P) S hr hd))
    (gap_reverse he ht hm)) (gap_window ht)
  linarith only [hs.trans hu,sq_pos_of_pos hp]

end QuantumSwitch.Accuracy.Lower.Rare
