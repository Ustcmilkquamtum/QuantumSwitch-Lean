import Accuracy.TwoSidedCorrection.CubeExpansion
import Accuracy.TwoSidedCorrection.Insertion

/-!
# From covariance of the resource to the two-insertion estimate

The sender representation may be arbitrary. Only simultaneous covariance
and invariance of the sender density matrix enter this proof. For the port
resource the sender unitary is the tensor power of the conjugate unitary.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Matrix Finset Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

def flatten (H : Blocks ι σ) : Matrix (ι × σ) (ι × σ) ℂ :=
  Matrix.of fun i j => H i.1 j.1 i.2 j.2

/-- Covariance of H and the sender marginal in (83). -/
def Covariant (ρ : Matrix σ σ ℂ) (H : Blocks ι σ) : Prop :=
  ∀ U : Matrix ι ι ℂ, Uᴴ * U = 1 →
    ∃ W : Matrix σ σ ℂ, Wᴴ * W = 1 ∧ Commute ρ W ∧ Commute (flatten H) (U ⊗ₖ W)

omit [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] in
theorem block_flatten (H : Blocks ι σ) (a b : ι) : block (flatten H) a b = H a b := rfl

omit [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] in
theorem block_kron (U : Matrix ι ι ℂ) (W : Matrix σ σ ℂ) (a b : ι) :
    block (U ⊗ₖ W) a b = U a b • W := rfl

omit [DecidableEq ι] [DecidableEq σ] in
theorem flatten_square (H : Blocks ι σ) : flatten (square H) = flatten H * flatten H := by
  apply block_ext
  intro a b
  simp only [block_mul, block_flatten, square, blockMul]

omit [DecidableEq ι] [DecidableEq σ] in
theorem block_commute {H : Blocks ι σ} {U : Matrix ι ι ℂ} {W : Matrix σ σ ℂ}
    (h : Commute (flatten H) (U ⊗ₖ W)) (a b : ι) :
    (∑ x, U x b • H a x) * W = W * (∑ x, U a x • H x b) := by
  have he := congrArg (fun X => block X a b) h.eq
  simpa only [block_mul, block_kron, block_flatten, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_mul, Matrix.mul_sum] using he

omit [DecidableEq ι] [DecidableEq σ] in
theorem tau_triple_sum (ρ : Matrix σ σ ℂ) (A B C : ι → Matrix σ σ ℂ) (u v w : ι → ℂ) :
    tau ρ ((∑ i, u i • A i) * (∑ j, v j • B j) * (∑ k, w k • C k)) =
    ∑ i, ∑ j, ∑ k, u i * v j * w k * tau ρ (A i * B j * C k) := by
  rw [Matrix.sum_mul, Matrix.sum_mul, tau_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum _ _ (u i • A i), Matrix.sum_mul, tau_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, tau_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [tau, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  ring

theorem tau_intertwining {ρ W A B : Matrix σ σ ℂ} (hw : Wᴴ * W = 1) (hρ : Commute ρ W)
    (h : A * W = W * B) : tau ρ A = tau ρ B := by
  have hw' : W * Wᴴ = 1 := mul_eq_one_comm.mp hw
  have he : A = W * B * Wᴴ := by rw [← h, Matrix.mul_assoc, hw', Matrix.mul_one]
  rw [he, Matrix.mul_assoc, tau_cycle hρ, Matrix.mul_assoc B, hw, Matrix.mul_one]

theorem Covariant.symmetry {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} (h : Covariant ρ H) :
    CubeSymmetry (tensor ρ H) := by
  intro U hu a c e b k f
  obtain ⟨W, hw, hρ, hH⟩ := h U hu
  have hD : Commute (flatten (square H)) (U ⊗ₖ W) := by
    rw [flatten_square]
    exact hH.mul_left hH
  have ha := block_commute hH a b
  have hc := block_commute hD c k
  have he := block_commute hH e f
  have hprod :
      ((∑ x, U x b • H a x) * (∑ y, U y k • square H c y) * (∑ z, U z f • H e z)) * W =
        W * ((∑ x, U a x • H x b) * (∑ y, U c y • square H y k) * (∑ z, U e z • H z f)) := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ W, hc,
      ← Matrix.mul_assoc, ha]
    simp only [Matrix.mul_assoc]
  have htr := tau_intertwining hw hρ hprod
  rw [tau_triple_sum, tau_triple_sum] at htr
  refine Eq.trans ?_ htr
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => mul_comm _ _

/-- Equation (89) with the fourth-moment constant made explicit. All
dimensions d ≥ 1 and every pair of ancillary spaces are covered. -/
theorem two_insertion_bound {α β r : Type*} [Fintype α] [Fintype β] [Fintype r]
    [DecidableEq α] [DecidableEq β] [DecidableEq r]
    (H : Blocks ι σ) (U : Matrix (ι × β) (ι × α) ℂ) (χ : Matrix σ r ℂ)
    {μ : ℝ} (h : BlockMoment (χ * χᴴ) H μ) (hμ : 0 ≤ μ)
    (hc : Covariant (χ * χᴴ) H) (hu : ‖U‖ ≤ 1) :
    ‖insertion H U χ‖ ^ 2 ≤ 180 * μ :=
  insertion_bound H U χ h hμ hc.symmetry.expansion hu

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
