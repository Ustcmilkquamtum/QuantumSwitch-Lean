import Accuracy.Allocation.Assembly
import Accuracy.Blocks.Lower
import Accuracy.Allocation.Test.Theorem
import Accuracy.Allocation.Factorial.Result
import Accuracy.Allocation.Physical.Result

/-!
# Allocation of the queries in an unrestricted simulator

The layout, the simulator and all query counts precede the choice
of the unknown overlap. All moment bounds are for actual experiments.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

theorem experiments : Experiments := by
  intro I _ _ _ T M N ε p C c hs hN hε he hp hp' hm
  obtain ⟨H,W,hf,hw⟩ := Factorial.physical C c hp hp' hm
  refine ⟨H,W,hf,?_⟩
  intro Z hz
  obtain ⟨A,A',hA,hA',hQ,hQ',hP⟩ := hw Z hz
  have hΓ : (L Z)ᴴ * L Z = Γ Z := by rw [L_adjoint,L_square hz]
  exact ⟨Test.tests hs hQ hN C hA hΓ hp.le hp' hε he,
    hP (Test.tilted_data hs hQ' (Physical.positive_selection c A' hN) he C hA')⟩

/-- Independent moment estimate from an exponential tilt on all histories. -/
theorem experiments_tilted : Experiments := by
  intro I _ _ _ T M N ε p C c hs hN hε he hp hp' hm
  obtain ⟨H,W,hf,hw⟩ := Physical.physical C c hp hp' hm
  refine ⟨H,W,hf,?_⟩
  intro Z hz
  obtain ⟨A,A',hA,hA',hQ,hQ',hP⟩ := hw Z hz
  have hΓ : (L Z)ᴴ * L Z = Γ Z := by rw [L_adjoint,L_square hz]
  exact ⟨Test.tests hs hQ hN C hA hΓ hp.le hp' hε he,
    hP (Test.tilted_data hs hQ' (Physical.positive_selection c A' hN) he C hA')⟩

theorem allocation :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 ≤ ε → ε ≤ 1/4 →
        b * (Fintype.card T:ℝ)^2 ≤ (M:ℝ)*N*Real.sqrt ε :=
  product_of experiments

theorem bounded (C : ℝ) (hc : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 < ε → ε ≤ 1/4 →
        min (M:ℝ) N ≤ C →
        b * (Fintype.card T:ℝ)^2 / Real.sqrt ε ≤ ((M + N:ℕ):ℝ) := by
  obtain ⟨a,ha,h⟩ := allocation
  refine ⟨a/C,div_pos ha hc,?_⟩
  intro T hd M N ε c hs hε he hl
  rw [Nat.cast_add]
  exact bounded_cost (Nat.cast_nonneg M) (Nat.cast_nonneg N) hε hc (h T hd c hs hε.le he) hl

theorem minimum_queries (C : ℝ) (hc : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 < ε → ε ≤ 1/4 →
        ((M + N:ℕ):ℝ) ≤ C * (Fintype.card T:ℝ)^2 / ε^(1/3 : ℝ) →
        b / ε^(1/6:ℝ) ≤ min (M:ℝ) N := by
  obtain ⟨a,ha,h⟩ := allocation
  refine ⟨a/C,div_pos ha hc,?_⟩
  intro T hd M N ε c hs hε he hl
  rw [Nat.cast_add] at hl
  exact third_cost (Nat.cast_nonneg M) (Nat.cast_nonneg N) hε
    (Nat.cast_pos.mpr (by omega)) hc (h T hd c hs hε.le he) hl

/-- The final exclusion in S3.2 is uniform in the target dimension. -/
theorem excludes_blocks (C : ℝ) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 < ε → ε < δ →
        ((M+N:ℕ):ℝ) ≤ C * (Fintype.card T:ℝ)^2 / ε^(1/3:ℝ) →
        ¬ Cut.Consecutive Cut.label c := by
  obtain ⟨b,hb,h⟩ := Blocks.circuit
  refine ⟨min (1/4) ((b/C)^(6:ℝ)),by positivity,?_⟩
  intro T hd M N ε c hs hε he hq ho
  have ht := (h T hd c ho hs hε (he.le.trans (min_le_left _ _))).trans hq
  have hv := (div_le_iff₀ (Real.sqrt_pos.mpr hε)).mp ht
  have hd' : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr (by omega)
  have hz : b/C ≤ ε^(1/6:ℝ) := by
    rw [div_le_iff₀ hc]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd')
    refine hv.trans_eq ?_
    rw [Real.sqrt_eq_rpow,show (1/6:ℝ) = 1/2 - 1/3 by norm_num,Real.rpow_sub hε]
    ring
  have hg := Real.rpow_le_rpow (div_pos hb hc).le hz (by norm_num : (0:ℝ) ≤ 6)
  rw [← Real.rpow_mul hε.le, show (1/6:ℝ) * 6 = 1 by norm_num,Real.rpow_one] at hg
  exact (he.trans_le (min_le_right _ _)).not_ge hg

end QuantumSwitch.Accuracy.Allocation
