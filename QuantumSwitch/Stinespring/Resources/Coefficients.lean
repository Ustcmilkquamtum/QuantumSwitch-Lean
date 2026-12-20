import QuantumSwitch.Stinespring.Resources.Trace
import QuantumSwitch.Stinespring.Resources.Phase
import QuantumSwitch.Stinespring.Programming.Conditional

/-!
# Coefficients of the conditional tensor-power program

The phase is shared by all sites. The off-diagonal entry for flag words
x,y has character given by the difference of the two total counts.
-/

namespace QuantumSwitch.Resource

open QIT Matrix Wires DME MeasureTheory

noncomputable section

variable {n : ℕ}

def amplitude (θ : ℝ) (b : Fin 2) : ℂ :=
  halfAmp * (if b = 0 then phase (-θ) else 1)

theorem amplitude_product (θ : ℝ) (x : Flags n) :
    ∏ i, amplitude θ (x i) = halfAmp ^ n * phase (-θ) ^ zeros x := by
  simp only [amplitude, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Finset.prod_filter, Finset.prod_const, zeros, Fintype.card_subtype]

theorem amplitude_pair (θ : ℝ) (x y : Flags n) :
    ∏ i, (amplitude θ (x i) * star (amplitude θ (y i))) =
      (phase (-θ) ^ zeros x * star (phase (-θ) ^ zeros y)) *
        (Fintype.card (Flags n) : ℂ)⁻¹ := by
  have ha : halfAmp ^ n * halfAmp ^ n = (Fintype.card (Flags n) : ℂ)⁻¹ := by
    rw [← mul_pow, halfAmp_square]
    simp [Flags, Words, one_div]
  rw [Finset.prod_mul_distrib, ← star_prod, amplitude_product, amplitude_product, star_mul,
    star_pow halfAmp, star_halfAmp, ← ha]
  ring

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (V₀ V : ReferenceIsometry T Z)

theorem conditional_entry (θ : ℝ) (b : Fin 2) (u : Z) (t : T) :
    (conditional V₀ V θ).matrix (b,u) t =
      amplitude θ b * (if b = 0 then V₀ else V).matrix u t := by
  fin_cases b <;> simp [conditional, conditionalMatrix, amplitude]

variable [Nonempty T]

theorem sample_entry (θ : ℝ) (a b : Fin 2) (u v : Z) :
    (sample V₀ V θ).matrix (a,u) (b,v) =
      (amplitude θ a * star (amplitude θ b)) *
        ((if a = 0 then V₀ else V).matrix * (State.maximallyMixed T).matrix *
          (if b = 0 then V₀ else V).matrixᴴ) u v := by
  change MatrixMap.ofReferenceIsometry (conditional V₀ V θ) (State.maximallyMixed T).matrix
    (a,u) (b,v) = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, conditional_entry,
    star_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sample_product (θ : ℝ) (x y : Flags n) (u v : Words n Z) :
    (∏ i, (sample V₀ V θ).matrix (x i,u i) (y i,v i)) =
      (phase (-θ) ^ zeros x * star (phase (-θ) ^ zeros y)) *
        blockCoefficient V₀ V (State.maximallyMixed T) x y u v := by
  simp_rw [sample_entry]
  rw [Finset.prod_mul_distrib, amplitude_pair, mul_assoc, blockCoefficient,
    Words.productState_matrix]
  simp only [data, Words.tensorIso, Words.tensor_adjoint, Words.tensor_mul, Words.tensor_entry]

theorem average_entry (x y : Flags n) (u v : Words n Z) :
    (∫ θ, (∏ i, (sample V₀ V θ).matrix (x i,u i) (y i,v i)) ∂angleLaw) =
      if zeros x = zeros y then blockCoefficient V₀ V (State.maximallyMixed T) x y u v
      else 0 := by
  simp_rw [sample_product]
  rw [integral_mul_const, phase_orthogonal]
  split <;> simp

end

end QuantumSwitch.Resource
