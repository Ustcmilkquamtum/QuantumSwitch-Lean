import Accuracy.TwoSidedCorrection.ReadoutPrefix

/-!
# Contraction of the branch with control one

Equation (113) up to the permutation of the A output records.
The error in the sender lift is used once, before any trace is taken.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial Ports
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T E : Type} [Fintype T] [Fintype E] [DecidableEq T] [DecidableEq E]
  {k n L : ℕ} {C t : ℝ}

set_option synthInstance.maxSize 1024 in
def encodedOne (n L : ℕ) (R : Readout T k t C) (V : Matrix (T × E) T ℂ) :=
  liftRead (LiveSpare n T E) (Words (k+1) T) R.F *
    prefixOp n L R.χ (block R.H) V

set_option synthInstance.maxSize 1024 in
def logicalOne (n L : ℕ) (R : Readout T k t C) (V : Matrix (T × E) T ℂ) :=
  (combinedOutput n V)ᴴ *
    (encoding R.η ⊗ₖ (1 : Matrix (LiveSpare n T E) (LiveSpare n T E) ℂ))ᴴ *
      encodedOne n L R V

def readoutCoefficient (C : ℝ) := 8 * C ^ 3 + amplitudeCoefficient (8192 * C ^ 2)

variable [Nonempty T] [Nonempty E]

set_option synthInstance.maxSize 1024 in
omit [Nonempty E] in
theorem encodedOne_iso (R : Readout T k (L : ℝ)⁻¹ C) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (hs : gramCoefficient (8192 * C ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    (V : Matrix (T × E) T ℂ) (hv : Vᴴ * V = 1) :
    (encodedOne n L R V)ᴴ * encodedOne n L R V = 1 :=
  iso_mul (liftRead_iso R.isometry) (prefix_iso R.moments hL hn R.rate hs V hv)

set_option synthInstance.maxSize 1024 in
theorem logicalOne_bound (R : Readout T k (L : ℝ)⁻¹ C) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (hs : gramCoefficient (8192 * C ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    (V : Matrix (T × E) T ℂ) (hv : Vᴴ * V = 1) :
    ‖logicalOne n L R V - V‖ ≤ readoutCoefficient C * (L : ℝ)⁻¹ ^ 3 := by
  let Q := combinedOutput n V
  let P := prefixOp n L R.χ (block R.H) V
  have hP : ‖P‖ ≤ 1 :=
    opNorm_le_one_of_isometry (prefix_iso R.moments hL hn R.rate hs V hv)
  have hQ : ‖Qᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry (combinedOutput_iso V hv)
  have he := liftRead_compare (α := LiveSpare n T E) R.χ R.H R.isometry (encoding R.η)
  rw [conjTranspose_add, conjTranspose_one, R.moments.hermitian] at he
  rw [readoutCoefficient, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (fixedAmplitude n L R.χ (block R.H) V) _).trans
    (add_le_add ?_ (fixedAmplitude_bound R.moments hL hn R.rate hs V hv))
  rw [logicalOne, encodedOne, fixed_prefix, ← Matrix.mul_assoc, Matrix.mul_assoc Qᴴ,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (right_contraction hP _).trans ((left_contraction hQ _).trans (he.trans R.close))

end

end QuantumSwitch.Accuracy.TwoSided.Program
