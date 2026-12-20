import Accuracy.TwoSidedCorrection.Sender
import Accuracy.TwoSidedCorrection.TensorBound

/-!
# Exact fourth-moment expansion with an ancillary contraction

This is the matrix identity (90), retaining all sender, receiver, target
and ancillary indices. Taking a norm then yields (89) for two insertions.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι α β σ r : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

/-- No equality of the input and output ancillary dimensions is assumed. -/
def insertion (H : Blocks ι σ) (U : Matrix (ι × β) (ι × α) ℂ) (χ : Matrix σ r ℂ) :
    Matrix ((ι × β × σ) × r) (ι × α) ℂ :=
  ((liftH β H * liftU σ U * liftH α H) ⊗ₖ (1 : Matrix r r ℂ)) * append χ

omit [DecidableEq ι] in
theorem block_five (H : Blocks ι σ) (U : Matrix (ι × β) (ι × α) ℂ) (a f : ι) :
    block ((liftH α H * (liftU σ U)ᴴ) * (liftH β (square H) * (liftU σ U * liftH α H))) a f =
    ∑ c, ∑ b, ∑ k, ∑ e, ((block U c b)ᴴ * block U k e) ⊗ₖ
      (H a b * square H c k * H e f) := by
  rw [block_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [block_mul, block_mul, Matrix.sum_mul]
  simp only [Matrix.mul_sum, block_mul, block_adjoint, block_liftH, block_liftU,
    Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem expectation_five (ρ : Matrix σ σ ℂ) (H : Blocks ι σ)
    (U : Matrix (ι × β) (ι × α) ℂ) :
    expectation ρ ((liftH α H * (liftU σ U)ᴴ) * (liftH β (square H) * (liftU σ U * liftH α H))) =
      contract (tensor ρ H) U := by
  apply block_ext
  intro a f
  rw [block_expectation, block_five, block_contract]
  simp only [compress_sum, compress_tensor, tensor]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

/-- The exact equality in (90) before applying any estimates. -/
theorem insertion_gram (H : Blocks ι σ) (hh : ∀ i j, (H i j)ᴴ = H j i)
    (U : Matrix (ι × β) (ι × α) ℂ) (χ : Matrix σ r ℂ) :
    (insertion H U χ)ᴴ * insertion H U χ = contract (tensor (χ * χᴴ) H) U := by
  let A := liftH β H * liftU σ U * liftH α H
  have ha : Aᴴ * A = (liftH α H * (liftU σ U)ᴴ) *
      (liftH β (square H) * (liftU σ U * liftH α H)) := by
    simp only [A, conjTranspose_mul, liftH_adjoint H hh, ← liftH_square, Matrix.mul_assoc]
  change ((A ⊗ₖ (1 : Matrix r r ℂ)) * append χ)ᴴ * ((A ⊗ₖ 1) * append χ) = _
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (append χ)ᴴ, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, append_expectation, ha, expectation_five]

theorem insertion_bound (H : Blocks ι σ) (U : Matrix (ι × β) (ι × α) ℂ)
    (χ : Matrix σ r ℂ) {μ : ℝ} (h : BlockMoment (χ * χᴴ) H μ) (hμ : 0 ≤ μ)
    (hm : 3 ≤ Fintype.card ι → ∃ a b, tensor (χ * χᴴ) H = model a b) (hu : ‖U‖ ≤ 1) :
    ‖insertion H U χ‖ ^ 2 ≤ 180 * μ := by
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, insertion_gram H h.adjoint]
  exact tensor_bound h hμ hm hu

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
