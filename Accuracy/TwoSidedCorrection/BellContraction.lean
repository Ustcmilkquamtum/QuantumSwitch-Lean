import Accuracy.TwoSidedCorrection.LocalMoments
import Accuracy.TwoSidedCorrection.LateDilation

/-!
# One Bell contraction for the early Choi program

The index α is the live input, β the isometry output (including its
purification), and σ the shared sender. We keep the sender throughout.
The coefficient √d in bell is the bra d⟨Φ_d| in the computational basis.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι α β σ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [Nonempty α]

def choiVector (V : Matrix β α ℂ) (p : α × β) : ℂ := purified V p.2 p.1

def bell (α β σ : Type*) [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq σ] :
    Matrix (β × σ) ((α × σ) × (α × β)) ℂ :=
  Matrix.of fun p q =>
    if q.1.1 = q.2.1 ∧ p.1 = q.2.2 ∧ p.2 = q.1.2 then (Real.sqrt (Fintype.card α) : ℂ)
    else 0

def localEstimator (α : Type*) [Fintype α] [DecidableEq α] (H : Matrix (β × σ) (β × σ) ℂ) :=
  (bell α β σ)ᴴ * H * bell α β σ

omit [DecidableEq β] in
theorem choi_normalized (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) :
    ∑ p, (starRingEnd ℂ) (choiVector V p) * choiVector V p = 1 := by
  have h := purified_normalized V hv
  rw [Matrix.trace_mul_comm] at h
  simpa [choiVector, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type] using h

omit [Nonempty α] in
theorem bell_gram :
    bell α β σ * (bell α β σ)ᴴ =
      (Fintype.card α : ℂ) ^ 2 • (1 : Matrix (β × σ) (β × σ) ℂ) := by
  have hs : (Real.sqrt (Fintype.card α) : ℂ) ^ 2 = (Fintype.card α : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;>
    simp [bell, Matrix.mul_apply, Fintype.sum_prod_type, ite_and,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite, sum_ite_irrel, hi, hx, ← pow_two, hs]

/-- The exact amplitude identity immediately before (97). -/
theorem bell_recovers (V : Matrix β α ℂ) :
    bell α β σ * single (α × σ) (choiVector V) = V ⊗ₖ (1 : Matrix σ σ ℂ) := by
  have h : (Real.sqrt (Fintype.card α) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hx : x = y <;>
    simp [bell, single, Matrix.mul_apply, Fintype.sum_prod_type, ite_and,
      ite_mul, mul_ite, sum_ite_irrel, choiVector, purified, hx, ← mul_assoc, h]

omit [Nonempty α] in
theorem localEstimator_adjoint (H : Matrix (β × σ) (β × σ) ℂ) (hh : Hᴴ = H) :
    (localEstimator α H)ᴴ = localEstimator α H := by
  simp only [localEstimator, conjTranspose_mul, conjTranspose_conjTranspose, hh, Matrix.mul_assoc]

theorem localEstimator_mean (V : Matrix β α ℂ) (H : Matrix (β × σ) (β × σ) ℂ) :
    let J := single (α × σ) (choiVector V)
    let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
    Jᴴ * localEstimator α H * J = Wᴴ * H * W := by
  intro J W
  have he : W = bell α β σ * J := (bell_recovers V).symm
  rw [he]
  simp only [localEstimator, conjTranspose_mul, Matrix.mul_assoc]

theorem localEstimator_second (V : Matrix β α ℂ) (H : Matrix (β × σ) (β × σ) ℂ)
    (hh : Hᴴ = H) :
    let J := single (α × σ) (choiVector V)
    let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
    Jᴴ * ((localEstimator α H)ᴴ * localEstimator α H) * J =
      (Fintype.card α : ℂ) ^ 2 • (Wᴴ * (H * H) * W) := by
  intro J W
  have he : W = bell α β σ * J := (bell_recovers V).symm
  have hmerge (A : Matrix (β × σ) (α × σ) ℂ) :
      bell α β σ * ((bell α β σ)ᴴ * A) = (Fintype.card α : ℂ) ^ 2 • A := by
    rw [← Matrix.mul_assoc, bell_gram, Matrix.smul_mul, Matrix.one_mul]
  rw [localEstimator_adjoint H hh, he]
  simp only [localEstimator, Matrix.mul_assoc, hmerge, Matrix.mul_smul, conjTranspose_mul]

/-- The quantities entering (98). The same-copy second moment is evaluated
before compressing the port resource, so the statement applies to arbitrary
sender inputs, including entangled ones. -/
theorem choi_moments (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) (H : Matrix (β × σ) (β × σ) ℂ)
    (hh : Hᴴ = H) :
    let J := single (α × σ) (productVector ι (choiVector V))
    let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
    ProgramMoments J (fun i => localAction i (localEstimator α H)) (Wᴴ * H * W)
      ((Fintype.card α : ℂ) ^ 2 • (Wᴴ * (H * H) * W)) := by
  have h := local_moments (ι := ι) (choi_normalized V hv) (localEstimator α H)
  dsimp only at h
  rw [localEstimator_mean V H, localEstimator_second V H hh] at h
  exact h

end

end QuantumSwitch.Accuracy.TwoSided.Program
