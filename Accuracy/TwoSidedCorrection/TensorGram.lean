import Accuracy.TwoSidedCorrection.Contractions
import Accuracy.TwoSidedCorrection.PermutationGram

/-!
# Counting the free target indices in the permutation Gram matrix

Each contraction of the permutation expansion in (90) is computed as
a finite sum. In particular the forward and reverse cycles are distinguished.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Finset PermutationGram

noncomputable section

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The six permutations in the order ace, cea, eac, cae, aec, eca. -/
def model (a b : Fin 3 → ℂ) : Tensor3 ι := fun i j k x y z =>
  (if x = i ∧ y = j ∧ z = k then a 0 else 0) +
  (if x = j ∧ y = k ∧ z = i then a 1 else 0) +
  (if x = k ∧ y = i ∧ z = j then a 2 else 0) +
  (if x = j ∧ y = i ∧ z = k then b 0 else 0) +
  (if x = i ∧ y = k ∧ z = j then b 1 else 0) +
  (if x = k ∧ y = j ∧ z = i then b 2 else 0)

theorem qAce_model (a b : Fin 3 → ℂ) :
    qAce (model (ι := ι) a b) = row (Fintype.card ι) a b 0 := by
  simp [qAce, model, sum_add_distrib, ite_and, sum_ite_irrel, row, Fin.sum_univ_three]
  ring

theorem qCea_model (a b : Fin 3 → ℂ) :
    qCea (model (ι := ι) a b) = row (Fintype.card ι) a b 1 := by
  simp [qCea, model, sum_add_distrib, ite_and, sum_ite_irrel, row, Fin.sum_univ_three]
  ring

theorem qEac_model (a b : Fin 3 → ℂ) :
    qEac (model (ι := ι) a b) = row (Fintype.card ι) a b 2 := by
  simp [qEac, model, sum_add_distrib, ite_and, sum_ite_irrel, row, Fin.sum_univ_three]
  ring

theorem qCae_model (a b : Fin 3 → ℂ) :
    qCae (model (ι := ι) a b) = row (Fintype.card ι) b a 0 := by
  simp [qCae, model, sum_add_distrib, ite_and, sum_ite_irrel, row, Fin.sum_univ_three]
  ring

theorem qAec_model (a b : Fin 3 → ℂ) :
    qAec (model (ι := ι) a b) = row (Fintype.card ι) b a 1 := by
  simp [qAec, model, sum_add_distrib, ite_and, sum_ite_irrel, row, Fin.sum_univ_three]
  ring

theorem qEca_model (a b : Fin 3 → ℂ) :
    qEca (model (ι := ι) a b) = row (Fintype.card ι) b a 2 := by
  simp [qEca, model, sum_add_distrib, ite_and, sum_ite_irrel, row, Fin.sum_univ_three]
  ring

theorem BlockMoment.coefficient_estimate {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} {μ : ℝ}
    (h : BlockMoment ρ H μ) (hd : 3 ≤ Fintype.card ι) (a b : Fin 3 → ℂ)
    (hm : tensor ρ H = model a b) :
    let d := (Fintype.card ι : ℝ)
    ‖a 0‖ ≤ 30 * μ ∧ d ^ 2 * ‖a 1‖ ≤ 30 * μ ∧ d * ‖a 2‖ ≤ 30 * μ ∧
      ∀ i, d * ‖b i‖ ≤ 30 * μ := by
  have hx : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm0 := h.nonneg (Classical.choice hx)
  refine coefficient_bounds (by exact_mod_cast hd) hm0 a b ?_ ?_ ?_ ?_
  · rw [← qAce_model, ← hm]
    exact h.qAce_bound
  · rw [← qCea_model, ← hm]
    exact h.qCea_bound hm0
  · rw [← qEac_model, ← hm]
    exact h.qEac_bound
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rw [← qCae_model, ← hm]
      exact h.qCae_bound
    · rw [← qAec_model, ← hm]
      exact h.qAec_bound
    · rw [← qEca_model, ← hm]
      exact h.qEca_bound

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
