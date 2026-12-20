import Accuracy.TwoSidedCorrection.ResourceMoments
import Accuracy.TwoSidedCorrection.ProductRegisters

/-!
# Scalar compression by covariant sender resources

The normalized full trace determines the compression on every input vector.
This also applies to a singular sender marginal and to the discarded part
of an encoding.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Kronecker ComplexOrder

noncomputable section

variable {ι σ r : Type*} [Fintype ι] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq r]

theorem unitary_scalar [Nonempty ι] (A : Matrix ι ι ℂ)
    (ha : ∀ U : Matrix ι ι ℂ, Uᴴ * U = 1 → Commute A U) :
    A = (A.trace / Fintype.card ι) • (1 : Matrix ι ι ℂ) := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (a b : ι) : A a a = A b b := by
    let p := Equiv.swap a b
    have h := congrFun (congrFun (ha _ (permute_unitary p)).eq (p b)) b
    simp [Matrix.mul_apply, permute, ite_mul, mul_ite] at h
    simpa [p] using h
  ext a b
  by_cases hab : a = b
  · subst b
    have ht : A.trace = (Fintype.card ι : ℂ) * A a a := by
      simp only [Matrix.trace, Matrix.diag_apply, fun i => he i a, sum_const, card_univ,
        nsmul_eq_mul]
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ht, mul_comm,
      mul_div_cancel_right₀ _ hd]
  have h := congrFun (congrFun (ha _ (phase_unitary b)).eq a) b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, phase, phase, ite_eq_left rfl,
    ite_eq_right hab, one_mul] at h
  have hI : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.im h
  have hz : A a b = 0 := by
    by_contra hh
    exact hI (mul_left_cancel₀ hh (h.trans (mul_one _).symm))
  simp [hab, hz]

omit [DecidableEq σ] in
theorem mean_trace (ρ : Matrix σ σ ℂ) (H : Blocks ι σ) :
    (meanBlocks ρ H).trace = (((1 : Matrix ι ι ℂ) ⊗ₖ ρ) * flatten H).trace := by
  simp [Matrix.trace, meanBlocks, tau, flatten, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, sum_ite_irrel]

theorem scalar_mean [Nonempty ι] {ρ : Matrix σ σ ℂ} {H : Blocks ι σ}
    (hc : Covariant ρ H) :
    meanBlocks ρ H =
      ((((1 : Matrix ι ι ℂ) ⊗ₖ ρ) * flatten H).trace / Fintype.card ι) • (1 : Matrix ι ι ℂ) := by
  rw [← mean_trace]
  apply unitary_scalar
  intro U hu
  obtain ⟨W,hw,hρ,hH⟩ := hc U hu
  unfold Commute SemiconjBy
  ext a b
  have h := tau_intertwining hw hρ (block_commute hH a b)
  rw [tau_sum, tau_sum] at h
  simp only [tau, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) h

omit [DecidableEq σ] in
theorem embed_mean (χ : Matrix σ r ℂ) (A : Matrix (ι × σ) (ι × σ) ℂ) :
    (Program.embed ι χ)ᴴ * (A ⊗ₖ (1 : Matrix r r ℂ)) * Program.embed ι χ =
      meanBlocks (χ * χᴴ) (block A) := by
  ext i j
  have ht : meanBlocks (χ * χᴴ) (block A) i j = (χᴴ * block A i j * χ).trace := by
    change ((χ * χᴴ) * block A i j).trace = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm χ]
  rw [ht]
  simp [Program.embed, block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.one_apply, apply_ite (starRingEnd ℂ), ite_mul, mul_ite, sum_ite_irrel, Finset.sum_mul]
  exact sum_comm

theorem block_moments {ρ : Matrix σ σ ℂ} {A : Matrix (ι × σ) (ι × σ) ℂ}
    {μ : ℝ} (hp : ρ.PosSemidef) (ha : Aᴴ = A)
    (hc : Commute ((1 : Matrix ι ι ℂ) ⊗ₖ ρ) A)
    (hm : meanBlocks ρ (block (A ^ 4)) = (μ : ℂ) • (1 : Matrix ι ι ℂ)) :
    BlockMoment ρ (block A) μ where
  positive := hp
  adjoint i j := by rw [← block_adjoint, ha]
  comm i j := by
    have h := congrArg (fun X => block X i j) hc.eq
    simpa [Commute, SemiconjBy, block_mul, block_kron, Matrix.one_apply, ite_smul, ite_mul,
      mul_ite] using h
  moment i := by
    have h : flatten (square (square (block A))) = A ^ 4 := by
      rw [flatten_square, flatten_square, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
      rfl
    rw [← h] at hm
    simpa only [meanBlocks, Matrix.of_apply, block_flatten, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] using congrFun (congrFun hm i) i

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
