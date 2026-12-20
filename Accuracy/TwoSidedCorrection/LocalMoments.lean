import Accuracy.TwoSidedCorrection.IndependentPrograms
import Accuracy.TwoSidedCorrection.MeanVariance

/-!
# Mean and variance for arbitrary local actions on independent copies

The program-space labels are finite without a choice of ordering. Keeping
them distinct ensures the proof does not reorder the shared live system.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset

noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem single_isometry {φ : β → ℂ} (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1) :
    (single α φ)ᴴ * single α φ = 1 := by
  ext x y
  rw [single_compression]
  by_cases h : x = y <;> simp [single, Matrix.one_apply, h, hφ]

omit [DecidableEq β] in
theorem product_normalized {φ : β → ℂ} (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1) :
    ∑ u, (starRingEnd ℂ) (productVector ι φ u) * productVector ι φ u = 1 := by
  simp only [productVector, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => β) (fun _ b => (starRingEnd ℂ) (φ b) * φ b)]
  simp [hφ]

theorem local_moments {φ : β → ℂ} (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1)
    (A : Matrix (α × β) (α × β) ℂ) :
    let J := single α (productVector ι φ)
    let B := single α φ
    ProgramMoments J (fun i => localAction i A) (Bᴴ * A * B) (Bᴴ * (Aᴴ * A) * B) := by
  intro J B
  have hr (i : ι) : localAction i A * J = response i φ (A * B) := local_response _ _ _
  have hg (i j : ι) : Jᴴ * ((localAction i A)ᴴ * localAction j A) * J =
      (response i φ (A * B))ᴴ * response j φ (A * B) := by
    rw [← hr, ← hr]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨single_isometry (product_normalized hφ), ?_, ?_, ?_⟩
  · intro i
    have ht : J = response i φ B := (untouched i φ).symm
    rw [Matrix.mul_assoc, hr, ht, response_same hφ, Matrix.mul_assoc]
  · intro i
    rw [hg, response_same hφ]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  · intro i j hij
    rw [hg, response_different hφ hij]
    simp only [B, Matrix.mul_assoc]

theorem local_mean_variance [Nonempty ι] {φ : β → ℂ}
    (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1) (A : Matrix (α × β) (α × β) ℂ) :
    let J := single α (productVector ι φ)
    let B := single α φ
    let M := programMean (fun i : ι => localAction i A)
    let P := Bᴴ * A * B
    Jᴴ * M * J = P ∧ programVariance M J P =
      (Fintype.card ι : ℂ)⁻¹ • (Bᴴ * (Aᴴ * A) * B - Pᴴ * P) := by
  have hm := local_moments (ι := ι) hφ A
  exact ⟨hm.mean_eq, hm.variance_eq⟩

end

end QuantumSwitch.Accuracy.TwoSided.Program
