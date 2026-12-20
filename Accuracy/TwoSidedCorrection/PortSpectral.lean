import Accuracy.TwoSidedCorrection.PortDimension
import Accuracy.TwoSidedCorrection.SenderIdentity

/-!
# Simultaneous diagonalization on the removable-row images

The weighted residual sum keeps the full operator on the unpaired
registers. In particular no scalar replacement of the unpaired resource is
made before proving compatibility with its Schur projectors.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Young.Bell Finset
open Young hiding spectral
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
  {μ ν : YoungDiagram} {I : Finset YoungDiagram}

theorem schurSystem : OrthogonalSystem I (schur T n) where
  adjoint μ _ := schur_adjoint _ _ μ
  square μ _ := schur_square _ _ μ
  orthogonal _ _ _ _ h := schur_orthogonal _ _ h

theorem sectorSystem : OrthogonalSystem I (sector T n) where
  adjoint ν _ := sector_adj ν
  square ν _ := sector_square ν
  orthogonal _ _ _ _ h := sector_orthogonal h

def joint (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (p : YoungDiagram × ℕ) :=
  rowImage T n p.1 p.2

def grid (I : Finset YoungDiagram) (d : ℕ) := I ×ˢ range d

theorem jointSystem [Nonempty T] (h : ∀ ν ∈ I, Full (Fintype.card T) ν) :
    OrthogonalSystem (grid I (Fintype.card T)) (joint T n) where
  adjoint _ _ := image_adj _ _
  square _ _ := image_square _ _
  orthogonal := by
    rintro ⟨ν,i⟩ hi ⟨ν',j⟩ hj hne
    obtain ⟨hv,hi⟩ := mem_product.mp hi
    obtain ⟨_,hj⟩ := mem_product.mp hj
    by_cases he : ν = ν'
    · subst ν'
      exact (h ν hv).system.orthogonal i hi j hj (fun he => hne (Prod.ext rfl he))
    exact image_orthogonal (Or.inr he)

theorem grid_sum [Nonempty T] (h : ∀ ν ∈ I, Full (Fintype.card T) ν)
    (hn : ∀ ν ∈ I, ν.card = n+1) :
    ∑ p ∈ grid I (Fintype.card T), joint T n p = ∑ ν ∈ I, sector T n ν := by
  rw [grid, sum_product]
  exact sum_congr rfl fun ν hv => (h ν hv).resolution (hn ν hv)

theorem amplify (f : YoungDiagram → ℂ) :
    (1 : Matrix T T ℂ) ⊗ₖ spectral I (schur T (n+1)) f =
      spectral I (sector T n) f := by
  ext x y
  simp [spectral, sector, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

theorem sector_action {f : YoungDiagram → ℂ} (hv : ν ∈ I) :
    spectral I (sector T n) f * image T n μ ν = f ν • image T n μ ν := by
  rw [← image_sector, ← Matrix.mul_assoc, sectorSystem.spectral_left f hv,
    Matrix.smul_mul]

theorem residual_action_image [Nonempty T] :
    residual T n μ * image T n μ ν =
      eigenvalue (Fintype.card T) μ ν • image T n μ ν := by
  rw [image, weight_sum, Matrix.mul_smul, Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← Matrix.mul_assoc, residual_piece, Matrix.smul_mul, smul_comm]

theorem residual_other_image [Nonempty T] {μ' : YoungDiagram} (h : μ' ≠ μ) :
    residual T n μ' * image T n μ ν = 0 := by
  rw [image, weight_sum, Matrix.mul_smul, Matrix.mul_sum]
  rw [sum_eq_zero (fun s _ => by rw [← Matrix.mul_assoc, residual_other h, Matrix.zero_mul]),
    smul_zero]

theorem residual_spectral (f : YoungDiagram → ℂ) :
    (∑ s : Fin (n+1), insertion T s * spectral I (schur T n) f * (insertion T s)ᴴ) =
      spectral I (residual T n) f := by
  simp only [spectral, residual, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  exact sum_comm

theorem residual_spectral_image [Nonempty T] (f : YoungDiagram → ℂ) (hm : μ ∈ I) :
    spectral I (residual T n) f * image T n μ ν =
      (f μ * eigenvalue (Fintype.card T) μ ν) • image T n μ ν := by
  classical
  rw [spectral, Matrix.sum_mul, sum_eq_single_of_mem μ hm, Matrix.smul_mul,
    residual_action_image, smul_smul]
  exact fun _ _ h => by rw [Matrix.smul_mul, residual_other_image h, smul_zero]

theorem sender_gram_image [Nonempty T] {J : Finset YoungDiagram}
    (p z : YoungDiagram → ℂ) (hv : ν ∈ I) (hm : μ ∈ J) :
    let W := senderMap (spectral I (schur T (n+1)) p) (spectral J (schur T n) z)
    Wᴴ * W * image T n μ ν =
      ((Fintype.card T : ℂ) / (n + 1) * (p ν * ((star (z μ) * z μ *
        eigenvalue (Fintype.card T) μ ν) * star (p ν)))) • image T n μ ν := by
  intro W
  unfold W
  rw [sender_gram]
  rw [schurSystem.spectral_adjoint, schurSystem.spectral_mul, residual_spectral,
    amplify, sectorSystem.spectral_adjoint, Matrix.smul_mul, Matrix.mul_assoc, sector_action hv,
    Matrix.mul_smul, Matrix.mul_assoc, residual_spectral_image _ hm, Matrix.mul_smul,
    sector_action hv, smul_smul, smul_smul, smul_smul]
  simp only [mul_assoc]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
