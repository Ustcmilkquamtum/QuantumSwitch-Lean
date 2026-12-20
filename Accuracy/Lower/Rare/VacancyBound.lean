import Accuracy.Lower.Rare.Vacancies

/-!
# Contractivity and the flagwise three-test probability
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Function Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (weight_scale)
open QuantumSwitch.Paper.Lower.Reverse (P Q R P_proj Q_proj R_proj)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_right)
open QuantumSwitch.Accuracy.Lower.Rare.Past (wave layout wave_weight)

variable {k n r : ℕ} (C : Protocol k n) {s t : Fin n}

def joint (s t : Fin n) (ω : Pattern n) (v : Vector C) : ℝ :=
  weight (R t (Paper.Lower.Reverse.Q s t (P s (wave C ω v))))

theorem wave_portion (ω τ : Pattern n) (v : Vector C) :
    wave C τ (portion C ω v) = if τ = ω then wave C τ v else 0 := by
  funext z
  by_cases h : τ = ω
  · rw [ite_eq_left h]
    exact ite_eq_left h
  · rw [ite_eq_right h]
    exact ite_eq_right h

theorem tested_wave (ω : Pattern n) (v : Vector C) :
    wave C ω (tested C s t v) = if ω s = replace ∧ ω t = replace then
      R t (Paper.Lower.Reverse.Q s t (P s (wave C ω v))) else 0 := by
  funext z
  unfold wave tested
  simp only [Equiv.symm_apply_apply]
  split <;> rfl

theorem tested_bound (v : Vector C) : weight (tested C s t v) ≤ weight v := by
  rw [← wave_weight,← wave_weight C v]
  apply Finset.sum_le_sum
  intro ω _
  rw [tested_wave]
  split
  · exact ((R_proj _).bound _).trans
      (((Q_proj _ _).bound _).trans ((P_proj _).bound _))
  rw [weight_zero]
  exact weight_nonneg _

variable [NeZero k]

theorem hole_bound (b : Bit) (hst : s ≠ t) (v : Vector C) :
    weight (hole C b s t v) ≤ weight v := by
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · rw [hole_tested C hst]
    exact tested_bound C v
  · rw [hole_flip C hst,hole_tested C hst.symm]
    exact tested_bound C v

theorem single_pattern (hst : s ≠ t) (ω : Pattern n)
    (hs : ω s = replace) (ht : ω t = replace) (v : Vector C) :
    weight (hole C 0 s t (portion C ω v)) = joint C s t ω v := by
  rw [hole_tested C hst,← wave_weight C (tested _ _ _ _),Finset.sum_eq_single ω]
  · rw [tested_wave,wave_portion,ite_eq_left ⟨hs,ht⟩,ite_eq_left rfl]
    rfl
  · intro τ _ hτ
    rw [tested_wave,wave_portion,ite_eq_right hτ]
    simp
  · simp

theorem Experiment.gap_zero (G : Experiment k r n) (ω : Pattern n) (hst : s ≠ t) :
    weight (G.gaps C ω 0 s t) =
      rate G.N.η ^ 2 * joint C s t (switched ω s t) (G.output C 0) := by
  rw [gaps,weight_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [single_pattern C hst _ (by simp [switched]) (by simp [switched,pair_right hst])]

theorem Experiment.gap_one (G : Experiment k r n) (ω : Pattern n) (hst : s ≠ t) :
    weight (G.gaps C ω 1 s t) =
      rate G.N.η ^ 2 * joint C t s (switched ω s t) (G.output C 1) := by
  rw [gaps,hole_flip C hst,weight_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [single_pattern C hst.symm _ (by simp [switched,pair_right hst]) (by simp [switched])]

end QuantumSwitch.Accuracy.Lower.Rare
