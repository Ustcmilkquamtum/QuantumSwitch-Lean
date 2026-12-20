import Accuracy.Allocation.Physical.Tape

/-! # Path contributions to the channel -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped Kronecker

namespace Tape

variable {I : Type} [Fintype I] {T X Y R D : Register}

def value (P : Tape I X Y) (U : CMatrix (Letter I)) (s t : ℝ) (ρ : CMatrix X) : CMatrix Y :=
  ∑ w, P.amp U s t w * ρ * (P.amp U s t w)ᴴ

theorem value_pure (V : Matrix Y X ℂ) (U : CMatrix (Letter I)) (s t : ℝ) (ρ : CMatrix X) :
    (pure V : Tape I X Y).value U s t ρ = V * ρ * Vᴴ := by
  rw [value]
  simp only [amp_pure]
  change (∑ _ : Words 0 (Letter I), V * ρ * Vᴴ) = _
  simp

theorem value_pre (P : Tape I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (U : CMatrix (Letter I)) (s t : ℝ) (ρ : CMatrix X) :
    (P.pre K n).value U s t ρ =
      P.value U s t (((s:ℂ)^n • K) * ρ * ((s:ℂ)^n • K)ᴴ) := by
  rw [value,value]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [amp_pre,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem value_burst (P : Tape I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (U : CMatrix (Letter I)) (s t : ℝ) (ρ : CMatrix (T × R)) :
    (P.burst C p).value U s t ρ =
      ∑ a : Letter I, P.value U s t
        ((((t:ℂ) • emit C p U a) ⊗ₖ (1 : CMatrix R)) * ρ *
        (((t:ℂ) • emit C p U a) ⊗ₖ (1 : CMatrix R))ᴴ) := by
  rw [value]
  change (∑ w : Words (P.m+1) (Letter I), _) = _
  rw [sum_prepend]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  rw [amp_burst,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Tape

end QuantumSwitch.Accuracy.Allocation.Physical
