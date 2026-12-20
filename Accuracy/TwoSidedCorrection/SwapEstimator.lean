import Accuracy.TwoSidedCorrection.MeanVariance
import Accuracy.TwoSidedCorrection.SwapSymmetry
import Accuracy.TwoSidedCorrection.Ideal

/-!
# The late program in (105)–(106)

The raw estimator is d times the mean of swaps with independent copies
of P/d. The two norm estimates are proved with constant one.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {ι α r : Type*} [Fintype ι] [Fintype α] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq r]

/-- The purification factor is left unchanged by every swap. -/
def scaledSwap (d : ℕ) (i : ι) :
    Matrix ((α × (ι → α)) × (ι → r)) ((α × (ι → α)) × (ι → r)) ℂ :=
  (d : ℂ) • swap i

def estimator (ι α r : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq r]
    (d : ℕ) := programMean (scaledSwap (ι := ι) (α := α) (r := r) d)

omit [Fintype α] [Fintype r] in
theorem scaledSwap_hermitian (d : ℕ) (i : ι) :
    (scaledSwap (α := α) (r := r) d i)ᴴ = scaledSwap d i := by
  simp [scaledSwap, conjTranspose_smul, swap_adjoint]

omit [Fintype α] [Fintype r] in
theorem estimator_hermitian (d : ℕ) :
    (estimator ι α r d)ᴴ = estimator ι α r d := by
  simp [estimator, programMean, conjTranspose_smul, Matrix.conjTranspose_sum, scaledSwap_hermitian]

theorem estimator_commutes (d : ℕ) (S : Matrix α α ℂ) :
    Commute (collective ι r S) (estimator ι α r d) := by
  have h (i : ι) : Commute (collective ι r S) (scaledSwap d i) := by
    show _ * scaledSwap d i = scaledSwap d i * _
    rw [scaledSwap, Matrix.mul_smul, Matrix.smul_mul, (collective_commutes S i).eq]
  show _ * estimator ι α r d = estimator ι α r d * _
  rw [estimator, programMean, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  exact congrArg _ (sum_congr rfl (fun i _ => (h i).eq))

theorem scaledSwap_moments (d : ℕ) (P : Matrix α α ℂ) (χ : Matrix α r ℂ)
    (hχ : (χ * χᴴ).trace = 1) (hρ : (d : ℂ) • (χ * χᴴ) = P) (hp : Pᴴ = P) :
    ProgramMoments (embed α (copies ι χ)) (scaledSwap d) P ((d : ℂ) ^ 2 • (1 : Matrix α α ℂ)) := by
  have hJ := copies_isometry (ι := ι) (α := α) χ hχ
  refine ⟨hJ, ?_, ?_, ?_⟩
  · intro i
    rw [scaledSwap, Matrix.mul_smul, Matrix.smul_mul, swap_mean χ hχ, hρ]
  · intro i
    rw [scaledSwap_hermitian]
    simp only [scaledSwap, Matrix.smul_mul, Matrix.mul_smul, swap_square, Matrix.mul_one, hJ,
      smul_smul, pow_two]
  · intro i j hij
    rw [scaledSwap_hermitian, hp, ← hρ]
    simp only [scaledSwap, Matrix.smul_mul, Matrix.mul_smul, smul_smul, swap_pair χ hχ hij]

theorem estimator_moments [Nonempty ι] (d : ℕ) (P : Matrix α α ℂ) (χ : Matrix α r ℂ)
    (hχ : (χ * χᴴ).trace = 1) (hρ : (d : ℂ) • (χ * χᴴ) = P) (hp : Pᴴ = P)
    (hP : P * P = P) :
    let J := embed α (copies ι χ)
    let Z := estimator ι α r d
    Jᴴ * Z * J = P ∧ programVariance Z J P =
      (Fintype.card ι : ℂ)⁻¹ • ((d : ℂ) ^ 2 • (1 : Matrix α α ℂ) - P) := by
  have hm := scaledSwap_moments (ι := ι) d P χ hχ hρ hp
  exact ⟨hm.mean_eq, by simpa only [estimator, hp, hP] using hm.variance_eq⟩

private theorem projected_variance_norm (d n : ℕ) (hd : 1 ≤ d) (P : Matrix α α ℂ)
    (hp : Pᴴ = P) (hP : P * P = P) :
    ‖(n : ℂ)⁻¹ • ((d : ℂ) ^ 2 • (1 : Matrix α α ℂ) - P)‖ ≤ (d : ℝ) ^ 2 / n := by
  let _ : CStarAlgebra (Matrix α α ℂ) := {}
  let D := (d : ℂ) ^ 2 • (1 : Matrix α α ℂ)
  have h₁ : 0 ≤ P := by
    have h := posSemidef_conjTranspose_mul_self P
    rw [hp,hP] at h
    exact h.nonneg
  have h₂ : 0 ≤ D := by
    have h := posSemidef_conjTranspose_mul_self ((d : ℂ) • (1 : Matrix α α ℂ))
    simpa [D, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two] using h.nonneg
  have hp' := opNorm_le_one_of_projection P hp hP
  have hD : ‖D‖ ≤ (d : ℝ) ^ 2 := by
    rw [show D = (d : ℂ) ^ 2 • (1 : Matrix α α ℂ) by rfl, norm_smul, norm_pow,
      Complex.norm_natCast]
    exact mul_le_of_le_one_right (sq_nonneg _) (opNorm_one_le _)
  have hb : ‖D - P‖ ≤ (d : ℝ) ^ 2 := by
    have h₃ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine (CStarAlgebra.norm_sub_le_max_of_nonneg h₂ h₁).trans (max_le hD ?_)
    exact hp'.trans (by nlinarith)
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Equations (105)–(106), in terms of the error map on the embedded
program. Here t is d²/n. -/
theorem estimator_clip [Nonempty ι] (d : ℕ) (hd : 1 ≤ d) (P : Matrix α α ℂ)
    (χ : Matrix α r ℂ) (hχ : (χ * χᴴ).trace = 1) (hρ : (d : ℂ) • (χ * χᴴ) = P)
    (hpχ : P * χ = χ) (hp : Pᴴ = P) (hP : P * P = P) :
    let J := embed α (copies ι χ)
    let Z := estimator ι α r d
    let E := programError (clipped Z) J P
    ‖Jᴴ * E‖ ≤ (d : ℝ)^2 / Fintype.card ι ∧ ‖E‖ ^ 2 ≤ (d : ℝ)^2 / Fintype.card ι := by
  intro J Z E
  obtain ⟨hmean,hvar⟩ := estimator_moments (ι := ι) d P χ hχ hρ hp hP
  have hs : (reflection P)ᴴ = reflection P := by
    rw [reflection, conjTranspose_sub, conjTranspose_add, hp, conjTranspose_one]
  have hint : reflection P * χ = χ := by
    rw [reflection, Matrix.sub_mul, Matrix.add_mul, hpχ, Matrix.one_mul, add_sub_cancel_right]
  have hb := clipping_bias_variance Z (collective ι r (reflection P)) J P
    (estimator_hermitian d) (collective_adjoint _ hs) hp hP
    (collective_intertwines _ _ hint) (estimator_commutes _ _)
  have hv : ‖programVariance Z J P‖ ≤ (d : ℝ) ^ 2 / Fintype.card ι := by
    rw [hvar]
    exact projected_variance_norm d _ hd P hp hP
  have hE : Jᴴ * E = Jᴴ * (clipped Z - Z) * J := by
    have hJ : Jᴴ * J = 1 := copies_isometry _ hχ
    rw [show E = clipped Z * J - J * P by rfl, Matrix.mul_sub, ← Matrix.mul_assoc Jᴴ J,
      hJ, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, hmean, Matrix.mul_assoc]
  rw [hE]
  exact ⟨hb.1.trans hv, hb.2.trans hv⟩

end

end QuantumSwitch.Accuracy.TwoSided.Program
