import Accuracy.TwoSidedCorrection.ClippingCompression

/-!
# Independent program registers, the exact mean and variance

One finite calculation supplies the coefficient d²/n in both (98) and
(105). The proof keeps the two factors in their original order, so no
commutation between operators sharing the live wire is required.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

def programMean (X : ι → Matrix β β ℂ) : Matrix β β ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i, X i

/-- Register moments prior to any compression of the port resource. -/
structure ProgramMoments (J : Matrix β α ℂ) (X : ι → Matrix β β ℂ)
    (P D : Matrix α α ℂ) : Prop where
  iso : Jᴴ * J = 1
  mean : ∀ i, Jᴴ * X i * J = P
  same : ∀ i, Jᴴ * ((X i)ᴴ * X i) * J = D
  different : ∀ i j, i ≠ j → Jᴴ * ((X i)ᴴ * X j) * J = Pᴴ * P

namespace ProgramMoments

variable {J : Matrix β α ℂ} {X : ι → Matrix β β ℂ} {P D : Matrix α α ℂ}
    (h : ProgramMoments J X P D)

include h

omit [Fintype ι] [DecidableEq β] in
theorem error_product (i j : ι) :
    (programError (X i) J P)ᴴ * programError (X j) J P =
      Jᴴ * ((X i)ᴴ * X j) * J - Pᴴ * P := by
  have hi : Jᴴ * (X i)ᴴ * J = Pᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (h.mean i)
  have h₀ : (X i * J)ᴴ * (X j * J) = Jᴴ * ((X i)ᴴ * X j) * J := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h₁ : (X i * J)ᴴ * (J * P) = Pᴴ * P := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, hi]
  have h₂ : (J * P)ᴴ * (X j * J) = Pᴴ * P := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, h.mean]
  have h₃ : (J * P)ᴴ * (J * P) = Pᴴ * P := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, h.iso, Matrix.one_mul]
  rw [programError, programError, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, h₀, h₁, h₂, h₃, sub_self, sub_zero]

omit [DecidableEq β] in
theorem mean_eq [Nonempty ι] : Jᴴ * programMean X * J = P := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [programMean, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [h.mean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

omit [DecidableEq β] in
theorem variance_eq [Nonempty ι] :
    programVariance (programMean X) J P = (Fintype.card ι : ℂ)⁻¹ • (D - Pᴴ * P) := by
  classical
  let n := (Fintype.card ι : ℂ)
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  let E (i : ι) := programError (X i) J P
  have hsum (i : ι) : ∑ j, (E i)ᴴ * E j = D - Pᴴ * P := by
    rw [sum_eq_single i]
    · simp only [E, h.error_product, h.same]
    · intro j _ hj
      rw [show E i = programError (X i) J P by rfl, show E j = programError (X j) J P by rfl,
        h.error_product, h.different i j hj.symm, sub_self]
    · simp
  have he : programError (programMean X) J P = n⁻¹ • ∑ i, E i := by
    simp only [E, programMean, programError, Matrix.smul_mul, Matrix.sum_mul, sum_sub_distrib,
      sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul]
    change n⁻¹ • _ - _ = n⁻¹ • _ - (n⁻¹ * n) • _
    rw [inv_mul_cancel₀ hn, one_smul]
  have hs : star n⁻¹ = n⁻¹ := by simp [n]
  rw [programVariance, he, conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, hsum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  change n⁻¹ • (n⁻¹ • (n • _)) = n⁻¹ • _
  rw [inv_smul_smul₀ hn]

end ProgramMoments

end

end QuantumSwitch.Accuracy.TwoSided
