import Accuracy.TwoSidedCorrection.Parameters
import Accuracy.TwoSidedCorrection.QueryOrder
import Accuracy.TwoSidedCorrection.BatchBound

/-!
# Accuracy note, Draft 2, Theorem S4.1

The same deterministic circuit handles every pair of channels. Its
three blocks consist of n early B queries, m receiver queries to A,
and n+1 late B queries in a common-dilation implementation. All query
names have a fixed order and all external references are allowed.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Routing

noncomputable section

set_option synthInstance.maxSize 4096

/-- The actual allocation, including the single live late call. -/
theorem fixed_length (T : Register) (hd : 2 ≤ Fintype.card T) {L : ℕ} (hL : threshold ≤ L) :
    let d := Fintype.card T
    ∃ m n : ℕ, n = d^2 * L ∧ m ≤ (2*d^2 - d)*L ∧
      m + (n + (n+1)) ≤ (4*d^2 - d)*L + 1 ∧
      ((m + (n + (n+1)) : ℕ) : ℝ) ≤ upperConstant * (d : ℝ)^2 * L ∧
      ∃ c : SwitchCircuit T m (n + (n+1)), ThreeBlocks m n (n+1) c ∧
        c.Simulates (upperConstant * (L : ℝ)⁻¹ ^ 3) := by
  intro d
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,n,⟨s⟩⟩ := threshold_setup T hL
  obtain ⟨c,hc,h⟩ := query_order (T := T) s (T.tensor T)
  refine ⟨k+1,n,s.count,s.ports,(count_bound s).1,(count_bound s).2,c,hc,?_⟩
  intro A B
  rw [h]
  exact (batch_bound s A (Dilation.canonical B)).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Equation (81), with one absolute constant for count and error. -/
theorem two_sided :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ T : Register, 2 ≤ Fintype.card T → ∀ L : ℕ, L₀ ≤ L →
        ∃ m n : ℕ, ((m + (n + (n+1)) : ℕ) : ℝ) ≤ C * (Fintype.card T : ℝ)^2 * L ∧
          ∃ c : SwitchCircuit T m (n + (n+1)), ThreeBlocks m n (n+1) c ∧
            c.Simulates (C * (L : ℝ)⁻¹ ^ 3) := by
  refine ⟨upperConstant,upperConstant_pos,threshold,
    lt_of_lt_of_le (by norm_num) threshold_ge,?_⟩
  intro T hd L hL
  obtain ⟨m,n,_,_,_,hc,c,ho,he⟩ := fixed_length T hd hL
  exact ⟨m,n,hc,c,ho,he⟩

theorem uniform_at (T : Register) (hd : 2 ≤ Fintype.card T) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1/4) :
    ∃ q, SwitchFeasible T ε q ∧ (q : ℝ) ≤
      uniformConstant * (Fintype.card T : ℝ)^2 / ε ^ (1/3 : ℝ) := by
  obtain ⟨ht,herror,hcost⟩ := lengthFor_bounds hε he
  obtain ⟨m,n,_,_,_,hc,c,_,hs⟩ := fixed_length T hd ht
  refine ⟨m+(n+(n+1)),⟨m,n+(n+1),rfl,c,hs.mono herror⟩,hc.trans ?_⟩
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hε _), uniformConstant]
  have hu := mul_le_mul_of_nonneg_left hcost (mul_nonneg upperConstant_pos.le
    (sq_nonneg (Fintype.card T : ℝ)))
  unfold cube at hu ⊢
  linarith only [hu]

/-- The two-variable uniform bound, witnessed by integer feasible costs. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
        ∃ q, SwitchFeasible T ε q ∧ (q : ℝ) ≤ C * (Fintype.card T : ℝ)^2 / ε ^ (1/3 : ℝ) :=
  ⟨uniformConstant,uniformConstant_pos,fun T hd _ hε he => uniform_at T hd hε he⟩

/-- The same consequence for the minimum query count. -/
theorem Q_bound (T : Register) (hd : 2 ≤ Fintype.card T) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1/4) :
    ∃ q : ℕ, Q T ε = (q : ℕ∞) ∧ (q : ℝ) ≤
      uniformConstant * (Fintype.card T : ℝ)^2 / ε ^ (1/3 : ℝ) := by
  obtain ⟨n,hn,hc⟩ := uniform_at T hd hε he
  obtain ⟨q,_,hq⟩ := minimumCost_attained (P := SwitchFeasible T ε) ⟨n,hn⟩
  have h := minimumCost_le hn
  rw [hq] at h
  exact ⟨q,hq,(Nat.cast_le.mpr (ENat.natCast_le_natCast.mp h)).trans hc⟩

end

end QuantumSwitch.Accuracy.TwoSided
