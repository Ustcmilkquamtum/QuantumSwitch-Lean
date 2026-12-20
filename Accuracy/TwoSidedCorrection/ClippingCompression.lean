import Accuracy.TwoSidedCorrection.Clipping
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Abel

/-!
# Bias and variance after clipping

The projection P on the live output need not commute with the estimator.
A single symmetry suffices: reflection about the range of P on the live
wire must extend to a Hermitian symmetry of the raw estimator which
preserves the resource embedding. This is the symmetry used in (106).
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The program error evaluated on the embedded input. -/
def programError (X : Matrix β β ℂ) (J : Matrix β α ℂ) (P : Matrix α α ℂ) :
    Matrix β α ℂ := X * J - J * P

def programVariance (X : Matrix β β ℂ) (J : Matrix β α ℂ) (P : Matrix α α ℂ) :
    Matrix α α ℂ := (programError X J P)ᴴ * programError X J P

def reflection (P : Matrix α α ℂ) := P + P - 1

omit [DecidableEq α] [DecidableEq β] in
theorem compressed_order {X Y : Matrix β β ℂ} (h : X ≤ Y) (J : Matrix β α ℂ) :
    Jᴴ * X * J ≤ Jᴴ * Y * J := by
  rw [Matrix.le_iff] at h ⊢
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same J

theorem commute_of_reflection {P X : Matrix α α ℂ} (h : Commute (reflection P) X) :
    Commute P X := by
  have he := h.eq
  simp only [reflection, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one] at he
  apply (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0))
  dsimp only
  rw [two_smul, two_smul]
  simpa only [sub_add_cancel] using congrArg (fun A : Matrix α α ℂ => A + X) he

omit [DecidableEq β] in
theorem commute_gram {S : Matrix β β ℂ} {P : Matrix α α ℂ} {A B : Matrix β α ℂ}
    (hs : Sᴴ = S) (hp : Pᴴ = P) (ha : S * A = A * reflection P)
    (hb : S * B = B * reflection P) : Commute P (Aᴴ * B) := by
  have hq : (reflection P)ᴴ = reflection P := by
    rw [reflection, conjTranspose_sub, conjTranspose_add, hp, conjTranspose_one]
  have ha' : Aᴴ * S = reflection P * Aᴴ := by
    simpa only [conjTranspose_mul, hq, hs] using congrArg Matrix.conjTranspose ha
  apply commute_of_reflection
  show reflection P * (Aᴴ * B) = Aᴴ * B * reflection P
  rw [← Matrix.mul_assoc, ← ha', Matrix.mul_assoc, hb, Matrix.mul_assoc]

omit [DecidableEq β] in
theorem error_intertwines {S X : Matrix β β ℂ} {P : Matrix α α ℂ} {J : Matrix β α ℂ}
    (hint : S * J = J * reflection P) (hc : Commute S X) :
    S * programError X J P = programError X J P * reflection P := by
  have hp : reflection P * P = P * reflection P := by
    simp only [reflection, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
  rw [programError, Matrix.mul_sub, ← Matrix.mul_assoc S X, hc.eq, Matrix.mul_assoc,
    hint, ← Matrix.mul_assoc S J, hint, Matrix.mul_assoc J, hp, Matrix.sub_mul,
    Matrix.mul_assoc X, Matrix.mul_assoc J]

private theorem dephase_eq {P X : Matrix α α ℂ} (hP : P * P = P) (h : Commute P X) :
    P * X * P + (1 - P) * X * (1 - P) = X := by
  have hs : X * P * P = X * P := by rw [Matrix.mul_assoc, hP]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hs, h.eq]
  abel

private theorem dephase_order {P X Y : Matrix α α ℂ} (hP : P * P = P) (hx : Commute P X)
    (hy : Commute P Y) (h₁ : P * X * P ≤ P * Y * P)
    (h₀ : (1 - P) * X * (1 - P) ≤ (1 - P) * Y * (1 - P)) : X ≤ Y := by
  simpa only [dephase_eq hP hx, dephase_eq hP hy] using add_le_add h₁ h₀

omit [DecidableEq α] [DecidableEq β] in
private theorem compressed_block (J : Matrix β α ℂ) (D : Matrix β β ℂ)
    (Q : Matrix α α ℂ) (hq : Qᴴ = Q) :
    Q * (Jᴴ * D * J) * Q = (J * Q)ᴴ * D * (J * Q) := by
  simp only [Matrix.mul_assoc, conjTranspose_mul, hq]

omit [DecidableEq α] in
private theorem variance_one (X : Matrix β β ℂ) (J : Matrix β α ℂ)
    (P : Matrix α α ℂ) (hx : Xᴴ = X) (hp : Pᴴ = P) (hP : P * P = P) :
    P * programVariance X J P * P = (J * P)ᴴ * ((X - 1) * (X - 1)) * (J * P) := by
  have he : programError X J P * P = (X - 1) * (J * P) := by
    rw [programError, Matrix.sub_mul, Matrix.mul_assoc J, hP, Matrix.mul_assoc,
      Matrix.sub_mul, Matrix.one_mul]
  have hh : P * programVariance X J P * P =
      (programError X J P * P)ᴴ * (programError X J P * P) := by
    simp only [programVariance, conjTranspose_mul, hp, Matrix.mul_assoc]
  rw [hh, he]
  simp only [conjTranspose_mul, conjTranspose_sub, hx, conjTranspose_one, Matrix.mul_assoc]

omit [DecidableEq β] in
private theorem variance_zero (X : Matrix β β ℂ) (J : Matrix β α ℂ)
    (P : Matrix α α ℂ) (hx : Xᴴ = X) (hp : Pᴴ = P) (hP : P * P = P) :
    (1 - P) * programVariance X J P * (1 - P) =
      (J * (1 - P))ᴴ * (X * X) * (J * (1 - P)) := by
  have he : programError X J P * (1 - P) = X * (J * (1 - P)) := by
    have hq : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
    rw [programError, Matrix.sub_mul, Matrix.mul_assoc J, hq, Matrix.mul_zero, sub_zero,
      Matrix.mul_assoc]
  have hh : (1 - P) * programVariance X J P * (1 - P) =
      (programError X J P * (1 - P))ᴴ * (programError X J P * (1 - P)) := by
    simp only [programVariance, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hp,
      Matrix.mul_assoc]
  rw [hh, he]
  simp only [conjTranspose_mul, hx, Matrix.mul_assoc]

/-- The two inequalities in (106) with the actual variance of the raw
estimator on the right. The first is a first-moment bias bound. -/
theorem clipping_bias_variance (Z S : Matrix β β ℂ) (J : Matrix β α ℂ)
    (P : Matrix α α ℂ) (hZ : Zᴴ = Z) (hs : Sᴴ = S) (hp : Pᴴ = P)
    (hP : P * P = P) (hint : S * J = J * reflection P) (hc : Commute S Z) :
    ‖Jᴴ * (clipped Z - Z) * J‖ ≤ ‖programVariance Z J P‖ ∧
      ‖programError (clipped Z) J P‖ ^ 2 ≤ ‖programVariance Z J P‖ := by
  let _ : CStarAlgebra (Matrix α α ℂ) := {}
  have hf := clipped_hermitian Z
  have hfc : Commute S (clipped Z) := (hc.symm.cfc_real clip).symm
  have hC : Commute P (Jᴴ * (clipped Z - Z) * J) := by
    rw [Matrix.mul_assoc]
    apply commute_gram hs hp hint
    rw [← Matrix.mul_assoc, (hfc.sub_right hc).eq, Matrix.mul_assoc, hint, Matrix.mul_assoc]
  have hv : Commute P (programVariance Z J P) :=
    commute_gram hs hp (error_intertwines hint hc) (error_intertwines hint hc)
  have hvf : Commute P (programVariance (clipped Z) J P) :=
    commute_gram hs hp (error_intertwines hint hfc) (error_intertwines hint hfc)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := clipped_order Z hZ
  have hq : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, hp, conjTranspose_one]
  have hUpper : Jᴴ * (clipped Z - Z) * J ≤ programVariance Z J P := by
    apply dephase_order hP hC hv
    · rw [compressed_block J _ _ hp, variance_one Z J P hZ hp hP]
      exact compressed_order h₄ _
    · rw [compressed_block J _ _ hq, variance_zero Z J P hZ hp hP]
      exact compressed_order h₂ _
  have hLower : -programVariance Z J P ≤ Jᴴ * (clipped Z - Z) * J := by
    apply dephase_order hP hv.neg_right hC
    · rw [compressed_block J _ _ hp, Matrix.mul_neg, Matrix.neg_mul, variance_one Z J P hZ hp hP]
      simpa only [Matrix.mul_neg, Matrix.neg_mul] using compressed_order h₃ (J * P)
    · rw [compressed_block J _ _ hq, Matrix.mul_neg, Matrix.neg_mul, variance_zero Z J P hZ hp hP]
      simpa only [Matrix.mul_neg, Matrix.neg_mul] using compressed_order h₁ (J * (1 - P))
  have hvar : programVariance (clipped Z) J P ≤ programVariance Z J P := by
    apply dephase_order hP hvf hv
    · rw [variance_one _ _ _ hf hp hP, variance_one _ _ _ hZ hp hP]
      exact compressed_order h₆ _
    · rw [variance_zero _ _ _ hf hp hP, variance_zero _ _ _ hZ hp hP]
      exact compressed_order h₅ _
  constructor
  · have hb : IsSelfAdjoint (Jᴴ * (clipped Z - Z) * J) := by
      rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
      simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose, hf, hZ,
        Matrix.mul_assoc]
    simpa only [norm_neg, max_self] using IsSelfAdjoint.norm_le_max_of_le_of_le hLower hUpper hb
  · rw [pow_two, ← l2_opNorm_conjTranspose_mul_self]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hvar
      (posSemidef_conjTranspose_mul_self _).nonneg

end

end QuantumSwitch.Accuracy.TwoSided
