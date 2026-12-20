import Accuracy.TwoSidedCorrection.SwapEstimator

/-!
# Instantiation with the common Stinespring isometry

A maximally mixed input has a basis purification. Its image under the
live isometry V is represented by the coefficient matrix V/√d. This
gives precisely the programs used by the late rotation, without any
bound on the output dimension.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [Nonempty α]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def purified (V : Matrix β α ℂ) : Matrix β α ℂ :=
  (Real.sqrt (Fintype.card α) : ℂ)⁻¹ • V

omit [Fintype β] [Nonempty α] [DecidableEq β] in
theorem purified_density (V : Matrix β α ℂ) :
    purified V * (purified V)ᴴ =
      V * ((Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ)) * Vᴴ := by
  have hs : (Real.sqrt (Fintype.card α) : ℂ) ^ 2 = (Fintype.card α : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  simp only [purified, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, inv_pow,
    ← pow_two, hs]

omit [DecidableEq β] in
theorem purified_normalized (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) :
    (purified V * (purified V)ᴴ).trace = 1 := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [purified_density, Matrix.trace_mul_cycle, hv, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hd]

omit [Fintype β] [DecidableEq β] in
theorem purified_scaled (V : Matrix β α ℂ) :
    (Fintype.card α : ℂ) • (purified V * (purified V)ᴴ) = V * Vᴴ := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [purified_density, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hd, one_smul]

omit [Nonempty α] [DecidableEq β] in
theorem purified_in_range (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) :
    V * Vᴴ * purified V = purified V := by
  rw [purified, Matrix.mul_smul, Matrix.mul_assoc, hv, Matrix.mul_one]

theorem late_estimator [Nonempty ι] (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) :
    let J := embed β (copies ι (purified V))
    let Z := estimator ι β α (Fintype.card α)
    let P := V * Vᴴ
    let E := programError (clipped Z) J P
    Zᴴ = Z ∧ (clipped Z)ᴴ = clipped Z ∧ ‖clipped Z‖ ≤ 2 ∧
    Jᴴ * Z * J = P ∧
    programVariance Z J P = (Fintype.card ι : ℂ)⁻¹ •
      ((Fintype.card α : ℂ) ^ 2 • (1 : Matrix β β ℂ) - P) ∧
    ‖Jᴴ * E‖ ≤ (Fintype.card α : ℝ) ^ 2 / Fintype.card ι ∧
      ‖E‖ ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 / Fintype.card ι := by
  have hp : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hP : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
  have hχ := purified_normalized V hv
  have hρ := purified_scaled V
  obtain ⟨h₁,h₂⟩ := estimator_moments (ι := ι) _ _ _ hχ hρ hp hP
  have h₃ := estimator_clip (ι := ι) (Fintype.card α) Fintype.card_pos _ _ hχ hρ
    (purified_in_range V hv) hp hP
  exact ⟨estimator_hermitian _, clipped_hermitian _, clipped_norm _, h₁, h₂,h₃⟩

end

end QuantumSwitch.Accuracy.TwoSided.Program
