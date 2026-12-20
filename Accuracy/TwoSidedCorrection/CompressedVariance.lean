import Accuracy.TwoSidedCorrection.BellContraction

/-!
# Compressing the program variance in (98)

The second moment is evaluated on the actual sender resource. Bounding it
prior to that compression would lose two powers of the small parameter.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

noncomputable section

variable {ι α β γ σ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq σ]
    [Nonempty ι]

namespace ProgramMoments

variable {J : Matrix β α ℂ} {X : ι → Matrix β β ℂ} {P D : Matrix α α ℂ}
    (m : ProgramMoments J X P D)

include m

omit [DecidableEq ι] [DecidableEq β] [DecidableEq γ] [Fintype γ] in
theorem compressed_variance (K : Matrix α γ ℂ) :
    Kᴴ * programVariance (programMean X) J P * K =
      (Fintype.card ι : ℂ)⁻¹ • (Kᴴ * D * K - (P * K)ᴴ * (P * K)) := by
  rw [m.variance_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq β] in
theorem compressed_variance_le (K : Matrix α γ ℂ) :
    ‖Kᴴ * programVariance (programMean X) J P * K‖ ≤ ‖Kᴴ * D * K‖ / Fintype.card ι := by
  let _ : CStarAlgebra (Matrix γ γ ℂ) := {}
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp : 0 ≤ Kᴴ * D * K - (P * K)ᴴ * (P * K) := by
    have h := (posSemidef_conjTranspose_mul_self (programError (X i) J P * K)).nonneg
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (programError (X i) J P),
      m.error_product, m.same] at h
    simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h
  have hl := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sub_le_self (Kᴴ * D * K) (posSemidef_conjTranspose_mul_self (P * K)).nonneg) hp
  rw [m.compressed_variance, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end ProgramMoments

namespace Program

def raw (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (H : Matrix (β × σ) (β × σ) ℂ) :=
  programMean (fun i : ι => localAction i (localEstimator α H))

def choi (ι σ : Type*) [Fintype ι] [DecidableEq σ] (V : Matrix β α ℂ) :=
  single (α × σ) (productVector ι (choiVector V))

omit [Nonempty ι] in
theorem raw_adjoint (H : Matrix (β × σ) (β × σ) ℂ) (hh : Hᴴ = H) :
    (raw ι α H)ᴴ = raw ι α H := by
  simp [raw, programMean, conjTranspose_smul, Matrix.conjTranspose_sum, local_adjoint,
    localEstimator_adjoint _ hh]

theorem choi_mean [Nonempty α] (V : Matrix β α ℂ) (hv : Vᴴ * V = 1)
    (H : Matrix (β × σ) (β × σ) ℂ) (hh : Hᴴ = H) :
    let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
    (choi ι σ V)ᴴ * raw ι α H * choi ι σ V = Wᴴ * H * W :=
  (choi_moments V hv H hh).mean_eq

/-- The exact finite variance and the inequality in (98). -/
theorem choi_variance [Nonempty α] (V : Matrix β α ℂ) (hv : Vᴴ * V = 1)
    (H : Matrix (β × σ) (β × σ) ℂ) (hh : Hᴴ = H) (K : Matrix (α × σ) γ ℂ) :
    let W := V ⊗ₖ (1 : Matrix σ σ ℂ)
    let P := Wᴴ * H * W
    let D := Wᴴ * (H * H) * W
    let E := programVariance (raw ι α H) (choi ι σ V) P
    Kᴴ * E * K = (Fintype.card ι : ℂ)⁻¹ •
        ((Fintype.card α : ℂ) ^ 2 • (Kᴴ * D * K) - (P * K)ᴴ * (P * K)) ∧
      ‖Kᴴ * E * K‖ ≤ (Fintype.card α : ℝ) ^ 2 * ‖Kᴴ * D * K‖ / Fintype.card ι := by
  have hm := choi_moments (ι := ι) V hv H hh
  refine ⟨?_, ?_⟩
  · simpa only [raw, choi, Matrix.mul_smul, Matrix.smul_mul] using hm.compressed_variance K
  · have hn := hm.compressed_variance_le K
    rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_pow, Complex.norm_natCast] at hn
    exact hn

end Program

end

end QuantumSwitch.Accuracy.TwoSided
