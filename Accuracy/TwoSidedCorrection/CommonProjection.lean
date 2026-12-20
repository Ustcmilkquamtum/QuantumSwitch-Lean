import Accuracy.TwoSidedCorrection.RecordEmbedding

/-!
# The common component in (113)

All A outputs are included in the two branch isometries. Compression
against the same normalized residual vector cancels the unused copies
and reduces the control-one estimate to the previously bounded overlap.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open Finset Ports Program Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T A E : Type} [Fintype T] [Fintype A] [Fintype E]
  [DecidableEq T] [DecidableEq A] [DecidableEq E]
  {k n L : ℕ} {t C : ℝ}

set_option synthInstance.maxSize 4096 in
theorem projectedOne (R : Readout T k t C)
    {U : Matrix (T × A) T ℂ} (hu : Uᴴ * U = 1) (V : Matrix (T × E) T ℂ) :
    (witness n R.η U V)ᴴ * oneBranch n L R U V =
      (U ⊗ₖ (1 : Matrix E E ℂ)) * logicalOne n L R V := by
  have he : combinedOutput n V = (1 : Matrix T T ℂ) ⊗ₖ programs n V := rfl
  rw [witness, oneBranch, conjTranspose_kronecker, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, unused_projection hu, Matrix.mul_one,
    logicalOne, he, conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker,
    conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

variable [Nonempty T] [Nonempty A] [Nonempty E]

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem projectedZero (R : Readout T k t C)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (witness n R.η U V)ᴴ * zeroBranch n R U V = zeroOrder U V := by
  rw [zeroBranch, ← Matrix.mul_assoc, witness_iso R.normalized hu hv, Matrix.one_mul]

set_option synthInstance.maxSize 4096 in
omit [Nonempty A] in
theorem projectedOne_bound (R : Readout T k (L : ℝ)⁻¹ C) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (hs : gramCoefficient (8192 * C ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖(witness n R.η U V)ᴴ * oneBranch n L R U V - oneOrder U V‖ ≤
      readoutCoefficient C * (L : ℝ)⁻¹ ^ 3 := by
  rw [projectedOne R hu, oneOrder, ← Matrix.mul_sub]
  refine (left_contraction ?_ _).trans (logicalOne_bound R hL hn hs V hv)
  exact (tensor_right_norm U).trans (opNorm_le_one_of_isometry hu)

end

end QuantumSwitch.Accuracy.TwoSided.Routing
