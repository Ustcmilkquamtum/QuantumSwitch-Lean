import QuantumSwitch.Stinespring.Programming.TraceEstimates
import QuantumSwitch.Channels.Wires

/-!
# Ideal projector rotations

For a projection P the operation with phase exp(-i x) on its range and
identity on its kernel is represented by I + (exp(-i x) - 1)P. We check
the group law, the final sign at π, and the exact conjugation formula.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real Wires

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp ((-x : ℝ) * Complex.I)

theorem phase_trig (x : ℝ) : phase x = (cos x : ℂ) - Complex.I * sin x := by
  unfold phase
  rw [Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, sub_eq_add_neg, mul_comm]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_pi : phase π = -1 := by simp [phase_trig]

theorem phase_star (x : ℝ) : star (phase x) = phase (-x) := by
  simp only [phase_trig, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem phase_mul_star (x : ℝ) : phase x * star (phase x) = 1 := by
  rw [phase_star, ← phase_add, add_neg_cancel, phase_zero]

theorem phase_coefficient (x : ℝ) :
    (phase x - 1) * star (phase x - 1) = 2 * (1 - (cos x : ℂ)) := by
  calc
    _ = phase x * star (phase x) - phase x - star (phase x) + 1 := by
      rw [star_sub, star_one]
      ring
    _ = _ := by
      rw [phase_mul_star, phase_star, phase_trig, phase_trig, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring

variable {H R : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

def rotation (P : CMatrix H) (x : ℝ) : CMatrix H := 1 + (phase x - 1) • P

theorem rotation_mul {P : CMatrix H} (hp : IsStarProjection P) (x y : ℝ) :
    rotation P x * rotation P y = rotation P (x+y) := by
  simp only [rotation, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hp.isIdempotentElem.eq, phase_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem rotation_adjoint {P : CMatrix H} (hp : IsStarProjection P) (x : ℝ) :
    (rotation P x)ᴴ = rotation P (-x) := by
  have hP : Pᴴ = P := hp.isSelfAdjoint
  rw [rotation, rotation, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_sub, star_one, phase_star, hP]

omit [Fintype H] in
@[simp] theorem rotation_zero (P : CMatrix H) : rotation P 0 = 1 := by simp [rotation]

theorem rotation_pi (P : CMatrix H) : rotation P π = -(2 * P - 1) := by
  rw [rotation, phase_pi]
  ext i j
  simp only [two_mul, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The rotation is a physical gate on H. -/
def rotationIso (P : CMatrix H) (hp : IsStarProjection P) (x : ℝ) :
    ReferenceIsometry H H where
  matrix := rotation P x
  isometry := by rw [rotation_adjoint hp, rotation_mul hp, neg_add_cancel, rotation_zero]

def ideal (P : CMatrix H) (hp : IsStarProjection P) (x : ℝ) : Channel H H :=
  Channel.ofReferenceIsometry (rotationIso P hp x)

theorem ideal_map {P : CMatrix H} (hp : IsStarProjection P) (x : ℝ) (X : CMatrix H) :
    (ideal P hp x).map X = rotation P x * X * (rotation P x)ᴴ :=
  MatrixMap.ofReferenceIsometry_apply (rotationIso P hp x) X

theorem ideal_add {P : CMatrix H} (hp : IsStarProjection P) (x y : ℝ) :
    (ideal P hp x).comp (ideal P hp y) = ideal P hp (x+y) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [comp_isometry (ideal_map hp y) (ideal_map hp x), rotation_mul hp, ideal_map]

theorem ideal_zero {P : CMatrix H} (hp : IsStarProjection P) :
    ideal P hp 0 = Channel.idChannel H := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [ideal_map, rotation_zero]
  simp [Channel.idChannel, MatrixMap.ofKraus]

omit [DecidableEq H] in
theorem double_commutator {P : CMatrix H} (hp : IsStarProjection P) (X : CMatrix H) :
    commutator P (commutator P X) = P * X + X * P - (P * X * P + P * X * P) := by
  simp only [commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P X,
    Matrix.mul_assoc X P P, ← Matrix.mul_assoc P X P, hp.isIdempotentElem.eq]
  abel

/-- Exact action of the ideal increment. -/
theorem rotation_sandwich {P : CMatrix H} (hp : IsStarProjection P) (x : ℝ)
    (X : CMatrix H) :
    rotation P x * X * (rotation P x)ᴴ =
      X - (Complex.I * sin x) • commutator P X -
        ((1 - cos x : ℝ) : ℂ) • commutator P (commutator P X) := by
  have hP : Pᴴ = P := hp.isSelfAdjoint
  rw [double_commutator hp]
  simp only [rotation, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hP, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, commutator]
  rw [mul_comm (star (phase x - 1)), phase_coefficient, star_sub, star_one, phase_star, phase_trig, phase_trig, Real.cos_neg,
    Real.sin_neg]
  ext i j
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq H] in
theorem keep_projection (R : Type) [Fintype R] [DecidableEq R]
    {P : CMatrix H} (hp : IsStarProjection P) : IsStarProjection (keep R P) := by
  constructor
  · change Matrix.kronecker P (1 : CMatrix R) * Matrix.kronecker P 1 = _
    unfold Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, hp.isIdempotentElem.eq, Matrix.one_mul]
    rfl
  · change (Matrix.kronecker P (1 : CMatrix R))ᴴ = _
    have hP : Pᴴ = P := hp.isSelfAdjoint
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, hP, Matrix.conjTranspose_one]
    rfl

omit [Fintype H] in
theorem keep_rotation (R : Type) [Fintype R] [DecidableEq R] (P : CMatrix H) (x : ℝ) :
    keep R (rotation P x) = rotation (keep R P) x := by
  unfold keep rotation Matrix.kronecker
  rw [Matrix.add_kronecker, Matrix.one_kronecker_one, Matrix.smul_kronecker]

theorem ideal_reference {P : CMatrix H} (hp : IsStarProjection P) (x : ℝ)
    (X : CMatrix (H × R)) :
    ((ideal P hp x).prod (Channel.idChannel R)).map X =
      X - (Complex.I * sin x) • commutator (keep R P) X -
        ((1 - cos x : ℝ) : ℂ) • commutator (keep R P) (commutator (keep R P) X) := by
  rw [ideal, prod_id_isometry]
  change keep R (rotation P x) * X * (keep R (rotation P x))ᴴ = _
  rw [keep_rotation, rotation_sandwich (keep_projection R hp)]

end

end QuantumSwitch.DME
