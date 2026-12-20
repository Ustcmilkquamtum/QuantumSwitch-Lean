import Accuracy.Lower.Sharp.Projected
import Accuracy.Lower.Sharp.Mixed
import Accuracy.Lower.Sharp.Private

/-!
# The dephasing lower bound via the exact mixed estimate and the first derivative

The constants in the mixed estimate and the ordered second moment are
respectively 2 and 9. The amplitude comparison uses a first derivative
at zero. The constant in the final asymptotic conclusion is explicit.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

variable {M N d : ℕ} {ε : ℝ} {c : SwitchCircuit Qubit M N}

theorem private_derivative (t : Plan c) :
    wir (fun w => wir (fun z => response c z w)) =
      overlap (t.key 0 0)
        ((ordered t isA false + ordered t (other isA) false) *ᵥ t.key 0 1) := by
  rw [mixed_derivative, Matrix.add_mulVec]
  have ha (A : Slots M N → Bool) :
      overlap (t.key 0 0) (ordered t A false *ᵥ t.key 0 1) = t.correlation A := by
    rw [Plan.key, Plan.key, ordered_acts]
    rfl
  rw [← ha, ← ha]
  simp only [overlap, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem mixed_exact (t : Plan c) (h : c.Simulates ε) (hm : 0 < M) (hn : 0 < N) :
    let H := ordered t isA false + ordered t (other isA) false
    let u := overlap (t.key 0 0) (H *ᵥ t.key 0 1)
    wir (fun w => wir (fun z => response c z w)) = u ∧
      ‖u - 1‖ ≤ (M:ℝ)*N*sSup (discrepancies c) ∧
      (M:ℝ)*N*sSup (discrepancies c) ≤ 2*M*N*ε := by
  dsimp only
  refine ⟨private_derivative t, ?_⟩
  rw [← private_derivative t, mixed_derivative]
  exact mixed_supremum t h hm hn

theorem through_first_order (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (hm : 0 < M) (hn : 0 < N) :
    1 ≤ 2 * M * N * ε + 7 * (Real.sqrt M + Real.sqrt N) * loss M N ε := by
  let w := t.correlation isA + t.correlation (other isA)
  have ht := norm_sub_le w (w - 1)
  rw [sub_sub_cancel, norm_one, add_comm] at ht
  exact ht.trans (add_le_add (mixed t h hm hn) (FirstOrder.both_orders t h hε hm hn))

private def directCost : ℝ := 2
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
    (he : ‖w - 1‖ ≤ 2 * M * N * ε) :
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
  have ho := FirstOrder.both_orders t h hε hm hn
  have hL := loss_nonneg (M := M) (N := N) (ε := ε)
  have ha := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg N) :
      (M : ℝ) ≤ M + N)) hL
  have hb := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg M) :
      (N : ℝ) ≤ (M : ℝ) + N)) hL
  exact qubit_arithmetic hε hm hn (by linarith only [ha,hb,ho]) (mixed t h hm hn)

/-- Accuracy note, §5.1, for the full finite adaptive circuit model. -/
theorem mixed_response_lower (hd : 2 ≤ d) {c : SwitchCircuit (.dim d) M N}
    (h : c.Simulates ε) (hε : 0 ≤ ε) (he : ε ≤ 1/4) :
    qubitConstant ≤ (M : ℝ) * N * (M + (N : ℝ)) * ε := by
  obtain ⟨c', hc'⟩ := Paper.Exact.transfer_simulates (by decide) hd h
  exact qubit_lower hc' hε (by linarith)

end QuantumSwitch.Accuracy.Lower.Sharp
