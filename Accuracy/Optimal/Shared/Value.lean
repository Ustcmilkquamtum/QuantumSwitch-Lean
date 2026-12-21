import Accuracy.Optimal.Shared.Retained

/-!
# Potential on the live helper list

The exponential scalar keeps track of the maximum further penalty.
The operator is supported on the projection of admissible memories.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T} {n R : ℕ}

def baseValue (n R : ℕ) (Q : CMatrix T) (w : T → ℂ) (η : ℝ) : CMatrix (Words n T) :=
  retained n R Q * wordPower n (damp w η) * retained n R Q

def liveScale (R : ℕ) (Q : CMatrix T) (w : T → ℂ) (η : ℝ) : ℝ :=
  Real.exp (2 * η * R + 4 * η * R * lengthSq (Q *ᵥ w))

def liveValue (n R : ℕ) (Q : CMatrix T) (w : T → ℂ) (η : ℝ) : CMatrix (Words n T) :=
  liveScale R Q w η • baseValue n R Q w η

theorem wordPower_nonneg (n : ℕ) {A : CMatrix T} (ha : 0 ≤ A) :
    0 ≤ wordPower n A := by
  simpa only [masked,Finset.mem_univ,ite_true,wordPower] using
    masked_pos (Finset.univ : Finset (Fin n)) ha

theorem baseValue_nonneg (n R : ℕ) (hq : IsStarProjection Q) {w : T → ℂ}
    (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    0 ≤ baseValue n R Q w η := by
  have hd := wordPower_nonneg n (damp_posDef hw ha (by linarith)).posSemidef.nonneg
  have hp := (hd.posSemidef.conjTranspose_mul_mul_same (retained n R Q)).nonneg
  rwa [show (retained n R Q)ᴴ = retained n R Q from (retained_proj _ _ hq).isSelfAdjoint] at hp

theorem liveValue_nonneg (n R : ℕ) (hq : IsStarProjection Q) {w : T → ℂ}
    (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    0 ≤ liveValue n R Q w η :=
  smul_nonneg (Real.exp_pos _).le (baseValue_nonneg _ _ hq hw ha hb)

theorem liveValue_active (n R : ℕ) (hq : IsStarProjection Q) (w : T → ℂ) (η : ℝ) :
    retained n R Q * liveValue n R Q w η * retained n R Q = liveValue n R Q w η := by
  rw [liveValue,baseValue,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,(retained_proj n R hq).isIdempotentElem.eq,
    Matrix.mul_assoc _ (retained n R Q) _,(retained_proj n R hq).isIdempotentElem.eq]

theorem compress_damp (hq : IsStarProjection Q) (w : T → ℂ) (η : ℝ) :
    Q * damp (Q *ᵥ w) η * Q = Q * damp w η * Q := by
  rw [damp,ray_mulVec,show Qᴴ = Q from hq.isSelfAdjoint,damp,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hq.isIdempotentElem.eq,
    Matrix.mul_assoc _ Q Q,hq.isIdempotentElem.eq,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.smul_mul]

theorem compress_power {E : Type} [Fintype E] (hq : IsStarProjection Q) (w : T → ℂ)
    (η : ℝ) {A : Matrix (Words n T) E ℂ} (he : wordPower n Q * A = A) :
    Aᴴ * wordPower n (damp (Q *ᵥ w) η) * A = Aᴴ * wordPower n (damp w η) * A := by
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,wordPower_adjoint,show Qᴴ = Q from hq.isSelfAdjoint] at hh
  have hf (B : CMatrix T) :
      Aᴴ * wordPower n (Q * B * Q) * A = Aᴴ * wordPower n B * A := by
    rw [wordPower_mul,wordPower_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hh,Matrix.mul_assoc _ (wordPower n Q),he]
  rw [← hf (damp (Q *ᵥ w) η),compress_damp hq,hf]

theorem baseValue_compress (n R : ℕ) (hq : IsStarProjection Q) (w : T → ℂ) (η : ℝ) :
    baseValue n R Q (Q *ᵥ w) η = baseValue n R Q w η := by
  have hh := compress_power hq w η (retained_active n R hq)
  rwa [show (retained n R Q)ᴴ = retained n R Q from (retained_proj _ _ hq).isSelfAdjoint] at hh

theorem liveScale_cost (hq : IsStarProjection Q) (w : T → ℂ) {v : T → ℂ}
    (hv : lengthSq v ≤ 1) {η : ℝ} (ha : 0 ≤ η) (R : ℕ) :
    liveScale R (shrink Q v) w η ≤ liveScale R Q w η * lossFactor R η (Q *ᵥ w) v := by
  rw [liveScale,liveScale,lossFactor,← Real.exp_add,Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left (shrink_cost hq w hv) (show 0 ≤ 4 * η * R by positivity)
  linarith

end QuantumSwitch.Accuracy.Optimal.Shared
