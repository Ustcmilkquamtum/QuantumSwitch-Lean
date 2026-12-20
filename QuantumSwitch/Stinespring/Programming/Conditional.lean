import QuantumSwitch.Stinespring.Programming.Rotation
import QIT.States.MaximallyMixed

/-!
# The conditional isometry and its program state

Write F₀ = |0⟩ ⊗ V₀ and F₁ = |1⟩ ⊗ V. The two ranges are orthogonal even
when the ranges of V₀ and V are not. The conditional isometry is
W = (exp(i θ) F₀ + F₁) / √2. Reflection about its range sends the encoded
input F₀ to exp(-i θ) F₁, leaving the full dilation output available.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real Wires

noncomputable section

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]

/-- Add a coherent flag to the output of an isometry. -/
def flagged (b : Fin 2) (V : ReferenceIsometry T Z) : ReferenceIsometry T (Fin 2 × Z) where
  matrix := Matrix.of fun r t => if r.1 = b then V.matrix r.2 t else 0
  isometry := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simpa [Matrix.conjTranspose_apply, Matrix.mul_apply] using
        congrFun (congrFun V.isometry i) j
    · intro a _ ha
      simp [Matrix.conjTranspose_apply, ha]
    · simp

@[simp] theorem flagged_entry (b c : Fin 2) (V : ReferenceIsometry T Z) (z : Z) (t : T) :
    (flagged b V).matrix (c,z) t = if c = b then V.matrix z t else 0 := rfl

theorem flagged_orthogonal {b c : Fin 2} (h : b ≠ c) (U V : ReferenceIsometry T Z) :
    (flagged b U).matrixᴴ * (flagged c V).matrix = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero ?_ |>.trans (Matrix.zero_apply _ _).symm
  rintro ⟨a,z⟩ _
  by_cases ha : a = b
  · subst a
    simp [Matrix.conjTranspose_apply, h]
  · simp [Matrix.conjTranspose_apply, ha]

/-- Normalization of each flag branch. -/
def halfAmp : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

@[simp] theorem star_halfAmp : star halfAmp = halfAmp := by
  simp only [halfAmp, Complex.star_def, map_inv₀, Complex.conj_ofReal]

theorem halfAmp_square : halfAmp * halfAmp = 1 / 2 := by
  rw [← sq, halfAmp, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def conditionalMatrix (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    Matrix (Fin 2 × Z) T ℂ :=
  (halfAmp * phase (-θ)) • (flagged 0 V₀).matrix + halfAmp • (flagged 1 V).matrix

theorem conditional_zero (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    (conditionalMatrix V₀ V θ)ᴴ * (flagged 0 V₀).matrix =
      (halfAmp * phase θ) • (1 : CMatrix T) := by
  rw [conditionalMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    (flagged 0 V₀).isometry, flagged_orthogonal (by decide : (1:Fin 2) ≠ 0)]
  simp only [star_mul, phase_star, neg_neg, star_halfAmp, smul_zero, add_zero, mul_comm]

theorem conditional_one (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    (conditionalMatrix V₀ V θ)ᴴ * (flagged 1 V).matrix =
      halfAmp • (1 : CMatrix T) := by
  rw [conditionalMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    (flagged 1 V).isometry, flagged_orthogonal (by decide : (0:Fin 2) ≠ 1)]
  simp only [star_halfAmp, smul_zero, zero_add]

theorem coefficient_cancel (θ : ℝ) :
    (halfAmp * phase (-θ)) * (halfAmp * phase θ) = 1/2 := by
  calc
    _ = (halfAmp * halfAmp) * (phase (-θ) * phase θ) := by ring
    _ = _ := by rw [halfAmp_square, ← phase_add, neg_add_cancel, phase_zero, mul_one]

def conditional (V₀ V : ReferenceIsometry T Z) (θ : ℝ) : ReferenceIsometry T (Fin 2 × Z) where
  matrix := conditionalMatrix V₀ V θ
  isometry := by
    conv_lhs => rhs; rw [conditionalMatrix]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, conditional_zero, conditional_one,
      smul_smul, smul_smul, coefficient_cancel, halfAmp_square, ← add_smul]
    norm_num

/-- The support projection for the program. -/
def projection (V₀ V : ReferenceIsometry T Z) (θ : ℝ) : CMatrix (Fin 2 × Z) :=
  (conditional V₀ V θ).matrix * (conditional V₀ V θ).matrixᴴ

theorem isProjection (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    IsStarProjection (projection V₀ V θ) := by
  let W := conditional V₀ V θ
  change IsStarProjection (W.matrix * W.matrixᴴ)
  constructor
  · change W.matrix * W.matrixᴴ * (W.matrix * W.matrixᴴ) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.matrixᴴ, W.isometry, Matrix.one_mul]
  · change (W.matrix * W.matrixᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- One program sample is the image of the maximally mixed input. -/
def sample [Nonempty T] (V₀ V : ReferenceIsometry T Z) (θ : ℝ) : State (Fin 2 × Z) :=
  (Channel.ofReferenceIsometry (conditional V₀ V θ)).applyState (State.maximallyMixed T)

theorem sample_matrix [Nonempty T] (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    (sample V₀ V θ).matrix =
      (((Fintype.card T : ℝ)⁻¹ : ℝ) : ℂ) • projection V₀ V θ := by
  change MatrixMap.ofReferenceIsometry (conditional V₀ V θ) (State.maximallyMixed T).matrix = _
  rw [MatrixMap.ofReferenceIsometry_apply, State.maximallyMixed_matrix,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rfl

/-- Column form of the decode identity in S3. -/
theorem reflect_input (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    (2 * projection V₀ V θ - 1) * (flagged 0 V₀).matrix =
      phase θ • (flagged 1 V).matrix := by
  change (2 * (conditionalMatrix V₀ V θ * (conditionalMatrix V₀ V θ)ᴴ) - 1) *
    (flagged 0 V₀).matrix = _
  rw [two_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc,
    conditional_zero, Matrix.mul_smul, Matrix.mul_one]
  rw [conditionalMatrix, smul_add, smul_smul, smul_smul,
    mul_comm (halfAmp * phase θ) (halfAmp * phase (-θ)), coefficient_cancel,
    show halfAmp * phase θ * halfAmp = (1/2) * phase θ by
      rw [mul_right_comm, halfAmp_square]]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end

end QuantumSwitch.DME
