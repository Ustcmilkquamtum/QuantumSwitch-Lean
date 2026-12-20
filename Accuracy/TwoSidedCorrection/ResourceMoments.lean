import Accuracy.TwoSidedCorrection.Wires
import Accuracy.TwoSidedCorrection.IdealBound

/-!
# The moment identities on arbitrary ancillary spaces

The resource data below concern only the target, senders and receivers.
The lemmas extend the identities to every ancillary dimension and derive
the analytical input estimates for the corrected amplitude.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι σ r α β : Type*} [Fintype ι] [Fintype σ] [Fintype r] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq r] [DecidableEq α] [DecidableEq β]

def meanBlocks (ρ : Matrix σ σ ℂ) (H : Blocks ι σ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => tau ρ (H i j)

/-- Sender coordinates of (83), before adjoining any ancillary system. -/
structure ResourceMoments (χ : Matrix σ r ℂ) (H : Blocks ι σ) (h μ : ℝ) : Prop where
  normalized : (χ * χᴴ).trace = 1
  bounded : ‖flatten H‖ ≤ 4
  covariance : Covariant (χ * χᴴ) H
  blocks : BlockMoment (χ * χᴴ) H μ
  h_nonneg : 0 ≤ h
  μ_nonneg : 0 ≤ μ
  first : meanBlocks (χ * χᴴ) H = (-h : ℂ) • (1 : Matrix ι ι ℂ)
  second : meanBlocks (χ * χᴴ) (square H) = (2 * h : ℂ) • (1 : Matrix ι ι ℂ)

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq σ] in
theorem expectation_liftH (ρ : Matrix σ σ ℂ) (H : Blocks ι σ) :
    expectation ρ (liftH α H) = meanBlocks ρ H ⊗ₖ (1 : Matrix α α ℂ) := by
  apply block_ext
  intro i j
  rw [block_expectation, block_liftH, compress_tensor]
  rfl

omit [DecidableEq σ] in
theorem append_correction (χ : Matrix σ r ℂ) (H : Blocks ι σ) {z : ℂ}
    (hm : meanBlocks (χ * χᴴ) H = z • (1 : Matrix ι ι ℂ)) :
    (append χ)ᴴ * correction α r H * append χ = z • (1 : Matrix (ι × α) (ι × α) ℂ) := by
  rw [correction, append_expectation, expectation_liftH, hm, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]

omit [DecidableEq ι] [DecidableEq σ] in
theorem correction_square (H : Blocks ι σ) :
    correction α r H * correction α r H = correction α r (square H) := by
  rw [correction, correction, ← Matrix.mul_kronecker_mul, liftH_square, Matrix.one_mul]

theorem withPorts_append_adjoint (U : Matrix (ι × β) (ι × α) ℂ) (χ : Matrix σ r ℂ) :
    (append (ι := ι) (α := β) χ)ᴴ * withPorts σ r U =
      U * (append (ι := ι) (α := α) χ)ᴴ := by
  simpa only [conjTranspose_mul, withPorts_adjoint, conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (withPorts_append Uᴴ χ)

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

omit [Fintype α] in
theorem hermitian : (correction α r H)ᴴ = correction α r H :=
  correction_adjoint H m.blocks.adjoint

theorem norm_correction : ‖correction α r H‖ ≤ 4 :=
  (correction_norm _).trans m.bounded

theorem average :
    (append χ)ᴴ * correction α r H * append χ = (-h : ℂ) • (1 : Matrix (ι × α) (ι × α) ℂ) :=
  append_correction χ H m.first

theorem average_square :
    (append χ)ᴴ * (correction α r H * correction α r H) * append χ =
      (2 * h : ℂ) • (1 : Matrix (ι × α) (ι × α) ℂ) := by
  rw [correction_square]
  exact append_correction χ (square H) m.second

theorem normalized_square :
    (append χ)ᴴ * ((1 + correction α r H) * (1 + correction α r H)) * append χ =
      (1 : Matrix (ι × α) (ι × α) ℂ) := by
  have hsum : (1 + correction α r H) * (1 + correction α r H) =
      1 + correction α r H + correction α r H + correction α r H * correction α r H := by
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, add_assoc]
  rw [hsum]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, append_isometry χ m.normalized,
    m.average, m.average_square, mul_smul, two_smul, neg_smul]
  abel

theorem single_bound : ‖correction α r H * append χ‖ ^ 2 ≤ 2 * h := by
  refine compressed_square_norm _ _ m.hermitian (by linarith [m.h_nonneg]) ?_
  push_cast
  exact m.average_square

theorem single_norm : ‖correction α r H * append χ‖ ≤ Real.sqrt (2 * h) :=
  Real.le_sqrt_of_sq_le m.single_bound

theorem double_bound {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖(correction β r H * (withPorts σ r U * (correction α r H * append χ)) :
      Matrix ((ι × β × σ) × r) (ι × α) ℂ)‖ ^ 2 ≤ 180 * μ := by
  rw [← insertion_as_product]
  exact two_insertion_bound H U χ m.blocks m.μ_nonneg m.covariance hu

theorem double_norm {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖(correction β r H * (withPorts σ r U * (correction α r H * append χ)) :
      Matrix ((ι × β × σ) × r) (ι × α) ℂ)‖ ≤
      Real.sqrt (180 * μ) :=
  Real.le_sqrt_of_sq_le (m.double_bound hu)

theorem square_norm : ‖(correction α r H * (correction α r H * append χ) :
    Matrix ((ι × α × σ) × r) (ι × α) ℂ)‖ ≤ Real.sqrt (180 * μ) := by
  have hs := m.double_norm (opNorm_one_le (ι × α))
  rwa [withPorts_one, Matrix.one_mul] at hs

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
