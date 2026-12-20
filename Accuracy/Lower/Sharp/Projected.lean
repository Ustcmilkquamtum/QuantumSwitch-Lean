import Accuracy.Lower.Sharp.Moving
import Accuracy.Lower.QubitBound

/-!
# Projecting the first derivative back to the private correlation

The wrong visible coordinates are paired with the derivative of the
marked ket. On the right visible coordinate we move the two marks to
the bra before bounding the derivative of the residual.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder

private theorem one_term_bound {J : Type} [Fintype J] [DecidableEq J]
    (f : J → ℂ) {L : ℝ} (hL : 0 ≤ L) (i : J)
    (h : ∑ j, f j = 0) (hsmall : ∀ j, j ≠ i → ‖f j‖ ≤ L) :
    ‖f i‖ ≤ Fintype.card J * L := by
  have hz := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [h] at hz
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j hj =>
    hsmall j (Finset.mem_erase.mp hj).1)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hL

variable {M N : ℕ} {c : SwitchCircuit Qubit M N} {ε : ℝ}

theorem derivative_error (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p : Bit) (hm : 0 < number M N p) :
    ‖overlap (t.key p 0) (T t p *ᵥ velocity t p 1 (p,0))‖ ≤
      4 * (Real.sqrt (number M N p) * loss M N ε) := by
  have he := one_term_bound
    (fun y : CT => overlap (t.amp p 0 0 y) (T t p *ᵥ velocity t p 1 y))
    (L := Real.sqrt (number M N p) * loss M N ε)
    (mul_nonneg (Real.sqrt_nonneg _) loss_nonneg) (p,0) (first_zero t p)
  rw [show Fintype.card CT = 4 by decide, Nat.cast_ofNat, Plan.amp_key] at he
  apply he
  intro y hy
  have hh : weight (t.amp p 0 0 y) ≤ allowance ε := by
    simpa only [Plan.amp, probe_zero] using t.wrong h hε p 0 y hy
  refine (overlap_le hh (velocity_power t p hm y)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), loss]
  ring

theorem projected (h : c.Simulates ε) (hε : 0 ≤ ε) (p : Bit)
    (hm : 0 < number M N p) (t : Plan c) :
    ‖overlap (t.dualLine p) (t.key p 1)‖ ≤ Real.sqrt (number M N p) * (5 * loss M N ε) := by
  have h₁ := derivative_error t h hε p hm
  rw [move_velocity] at h₁
  have h₂ := overlap_le (t.dual_power p) (velocity_mismatch t h hε p hm)
  rw [overlap_sub_right, Real.sqrt_mul (by positivity)] at h₂
  have h₃ := norm_sub_le (overlap (t.dualLine p) (velocity t p 1 (p,0)))
    (overlap (t.dualLine p) (velocity t p 1 (p,0)) - overlap (t.dualLine p) (t.key p 1))
  rw [sub_sub_cancel] at h₃
  unfold loss at *
  linarith

theorem one_order (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p : Bit) (hm : 0 < number M N p) :
    ‖t.correlation (early p)‖ ≤ 7 * Real.sqrt (number M N p) * loss M N ε := by
  let y := line (t.twice (early p) false ground) (0,1) (0,1)
  have h₁ : ‖t.correlation (early p) - overlap (t.dualLine p) (t.key 0 1)‖ ≤
      loss M N ε := by
    rw [← t.move_key]
    change ‖overlap (t.key 0 0) y - overlap (t.key p 0) y‖ ≤ _
    rw [← overlap_sub_left]
    exact overlap_le (t.key_close h hε 0 p 0) (t.mark_zero_power p false _ _)
  have h₂ : ‖overlap (t.dualLine p) (t.key 0 1) - overlap (t.dualLine p) (t.key p 1)‖ ≤
      loss M N ε := by
    rw [← overlap_sub_right, loss, mul_comm]
    exact overlap_le (t.dual_power p) (t.key_close h hε 0 p 1)
  have h₃ := projected h hε p hm t
  have hs : 1 ≤ Real.sqrt (number M N p) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hl := mul_le_mul_of_nonneg_right hs (loss_nonneg (M := M) (N := N) (ε := ε))
  have triangle (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (x - y) y)
  linarith only [h₁, h₂, h₃, hl,
    triangle (t.correlation (early p)) (overlap (t.dualLine p) (t.key 0 1)),
    triangle (overlap (t.dualLine p) (t.key 0 1)) (overlap (t.dualLine p) (t.key p 1))]

theorem both_orders (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (hm : 0 < M) (hn : 0 < N) :
    ‖t.correlation isA + t.correlation (other isA)‖ ≤
      7 * (Real.sqrt M + Real.sqrt N) * loss M N ε := by
  have h₁ := one_order t h hε 1 (by simpa using hm)
  have h₀ := one_order t h hε 0 (by simpa using hn)
  rw [number_one, early_one] at h₁
  rw [number_zero, early_zero] at h₀
  exact (norm_add_le _ _).trans (by linarith)

end QuantumSwitch.Accuracy.Lower.FirstOrder
