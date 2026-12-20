import Accuracy.Allocation.Cap.Partial
import Accuracy.Allocation.Cap.Pinch

/-! # A bounded test on the stopped private prefix alone -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Cap
open Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The prefix test before clipping. Its small partial trace survives
removal of the returned flag. -/
theorem partial_bound (Z : CMatrix (Pair I)) (hz : ‖Z‖ ≤ 1/2) (c : Color) (r : ℕ) :
    let B := over Z c c (Finset.univ : Finset (Fin r))
    0 ≤ forget B ∧ B ≤ liftX (forget B) ∧ averaged (forget B) ≤
      (2 * (r / dim I)) • (1 : CMatrix (Words r (Letter I))) := by
  intro B
  have hb : 0 ≤ B := over_nonneg Z c _
  refine ⟨forget_pos hb,forget_bound hb,?_⟩
  rw [averaged_forget]
  exact pair_trace_le hz c r

theorem cap (Z : CMatrix (Pair I)) (hz : ‖Z‖ ≤ 1/2) (c : Color) (r : ℕ)
    (h₀ : 0 ≤ over Z c c (Finset.univ : Finset (Fin r)))
    (h₁ : ‖over Z c c (Finset.univ : Finset (Fin r))‖ ≤ 2 * (1 + r / dim I)) :
    ∃ J : CMatrix (I × Words r (Letter I)), 0 ≤ J ∧
      J ≤ (3*(1+r/dim I)) • (1 : CMatrix _) ∧
      averaged J ≤ (6*(1+r/dim I)*(r/dim I)) • (1 : CMatrix _) ∧
      over Z c c (Finset.univ : Finset (Fin r)) ≤ liftX J := by
  have hd := dim_pos I
  let a : ℝ := 3*(1+r/dim I)
  have ha : 0 ≤ a := by unfold a; positivity
  let B := over Z c c (Finset.univ : Finset (Fin r))
  obtain ⟨hp,hb,ht⟩ := partial_bound Z hz c r
  refine ⟨a • clip (forget B),smul_nonneg ha (clip_nonneg hp),
    smul_le_smul_of_nonneg_left (clip_one hp) ha,?_,?_⟩
  · rw [averaged_smul]
    refine (smul_le_smul_of_nonneg_left ((averaged_mono (clip_le hp)).trans ht) ha).trans_eq ?_
    rw [smul_smul,show a * (2 * (r / dim I)) = 6*(1+r/dim I)*(r/dim I) by unfold a; ring]
  · have hc : 1 + 2*(1+r/dim I) ≤ a := by
      have : 0 ≤ (r:ℝ) / dim I := by positivity
      unfold a
      linarith
    rw [lift_smul,← lift_clip hp]
    exact (le_clip h₀ h₁).trans ((smul_le_smul_of_nonneg_right hc (clip_nonneg h₀)).trans
      (smul_le_smul_of_nonneg_left (clip_mono h₀ hb) ha))

/-- The two spectral inputs to `cap` hold for all physically allowed Z. -/
theorem exists_test (Z : CMatrix (Pair I)) (hz : ‖Z‖ ≤ 1/2) (c : Color) (r : ℕ) :
    ∃ J : CMatrix (I × Words r (Letter I)), 0 ≤ J ∧
      J ≤ (3*(1+r/dim I)) • (1 : CMatrix _) ∧
      averaged J ≤ (6*(1+r/dim I)*(r/dim I)) • (1 : CMatrix _) ∧
      over Z c c (Finset.univ : Finset (Fin r)) ≤ liftX J :=
  cap Z hz c r (over_nonneg Z c _) (gram_bound hz c _)

end QuantumSwitch.Accuracy.Allocation.Cap
