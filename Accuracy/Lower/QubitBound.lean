import Accuracy.Lower.Ordered
import Paper.Exact.Dimension
import Paper.Exact.Omitted

/-!
# A mixed response at complete dephasing (accuracy note, Lemma 5.1)

Combining the two ordered estimates with the mixed coefficient forces
a positive absolute lower bound on M N (M+N) ε. All numerical constants
below are explicit. Restriction to a qubit code preserves both counts.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open QIT

variable {M N d : ℕ} {ε : ℝ} {c : SwitchCircuit Qubit M N}

namespace Plan

theorem move_key (t : Plan c) (p : Bit) :
    overlap (t.key p 0) (line (t.twice (early p) false ground) (0,1) (0,1)) =
      overlap (t.dualLine p) (t.key 0 1) := by
  have he := congrArg (fun F : MatrixMap CT CT =>
    F (Matrix.single (0,1) (p,0) 1) (0,1) (p,0))
    (t.move_twice (early p) false ground ground)
  simp only [cross_single] at he
  exact he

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
  have h₃ := t.at_zero h hε p hm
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
      14 * Real.sqrt ((M : ℝ) + N) * loss M N ε := by
  have h₁ := t.one_order h hε 1 (by simpa using hm)
  have h₀ := t.one_order h hε 0 (by simpa using hn)
  rw [number_one, early_one] at h₁
  rw [number_zero, early_zero] at h₀
  have hL := loss_nonneg (M := M) (N := N) (ε := ε)
  have ha := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg N) :
      (M : ℝ) ≤ M + N)) hL
  have hb := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg M) :
      (N : ℝ) ≤ (M : ℝ) + N)) hL
  exact (norm_add_le _ _).trans (by linarith)

end Plan

private def directCost := 8 * (Real.exp 1 ^ 2 + 1) ^ 2
private def orderedCost := 14 ^ 2 * (32 * 3) * Real.exp 3 ^ 2

/-- Absolute constant, independent of the target dimension and the
error parameter. -/
def qubitConstant : ℝ := (2 * directCost + orderedCost)⁻¹

theorem qubitConstant_pos : 0 < qubitConstant := by
  unfold qubitConstant directCost orderedCost
  positivity

private theorem qubit_arithmetic (hε : 0 ≤ ε) (hm : 0 < M) (hn : 0 < N)
    {w : ℂ}
    (hw : ‖w‖ ≤ 14 * Real.sqrt ((M : ℝ) + N) * loss M N ε)
    (he : ‖w - 1‖ ≤ (Real.exp 1 ^ 2 + 1) * N * ((Real.exp 1 ^ 2 + 1) * M * (8 * ε))) :
    qubitConstant ≤ (M : ℝ) * N * (M + (N : ℝ)) * ε := by
  let q := (M : ℝ) + N
  let x := (M : ℝ) * N * q * ε
  let y := 14 * Real.sqrt q * loss M N ε
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast (show 1 ≤ M + N by omega)
  have hg : ‖w - 1‖ ≤ directCost * x := by
    refine he.trans ?_
    have h₁ : 0 ≤ directCost := by unfold directCost; positivity
    have h₂ := mul_le_mul_of_nonneg_right hq
      (by positivity : 0 ≤ directCost * (M : ℝ) * N * ε)
    unfold x directCost at *
    linarith only [h₂]
  have h1 : 1 ≤ directCost * x + y := by
    have ht := norm_sub_le w (w - 1)
    rw [sub_sub_cancel, norm_one] at ht
    exact ht.trans (by rw [add_comm]; exact add_le_add hg hw)
  have hy : y ^ 2 = orderedCost * x := by
    have hp : 0 ≤ power M N := by unfold power; positivity
    unfold y loss
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ q),
      Real.sq_sqrt (allowance_nonneg hε), Real.sq_sqrt hp]
    unfold x orderedCost allowance power
    ring
  have hc : 0 < 2 * directCost + orderedCost := by unfold directCost orderedCost; positivity
  change (2 * directCost + orderedCost)⁻¹ ≤ x
  apply (inv_le_iff_one_le_mul₀ hc).mpr
  nlinarith only [h1, hy, sq_nonneg (y - 1)]

theorem qubit_lower (h : c.Simulates ε) (hε : 0 ≤ ε) (he : ε < 1/2) :
    qubitConstant ≤ (M : ℝ) * N * (M + (N : ℝ)) * ε := by
  obtain ⟨hm, hn⟩ := Paper.Exact.both_queries h he (by decide : (0 : Bit) ≠ 1)
  obtain ⟨t⟩ := has_plan c
  exact qubit_arithmetic hε hm hn (t.both_orders h hε hm hn) (t.mixed h hm hn)

/-- Accuracy note, §5.1, for the full finite adaptive circuit model. -/
theorem mixed_response_lower (hd : 2 ≤ d) {c : SwitchCircuit (.dim d) M N}
    (h : c.Simulates ε) (hε : 0 ≤ ε) (he : ε ≤ 1/4) :
    qubitConstant ≤ (M : ℝ) * N * (M + (N : ℝ)) * ε := by
  obtain ⟨c', hc'⟩ := Paper.Exact.transfer_simulates (by decide) hd h
  exact qubit_lower hc' hε (by linarith)

end QuantumSwitch.Accuracy.Lower
