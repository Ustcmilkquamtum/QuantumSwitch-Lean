import QuantumSwitch.Stinespring.Environment

/-!
# Counting an environment record

The reduced channel is unchanged under an arbitrary rotation of the
environment, even though the probability of an individual fixed detector
outcome contains interference terms.
-/

namespace QuantumSwitch.Counting

open QIT Matrix Wires
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  {A : Channel T T} (v : Dilation A E)

def kraus (m : E) := slice v.iso.matrix m

def record (X : CMatrix T) (m : E) := kraus v m * X * (kraus v m)ᴴ

def probability (ρ : State T) (m : E) := (record v ρ.matrix m).trace

theorem probability_nonneg (ρ : State T) (m : E) : 0 ≤ probability v ρ m :=
  (ρ.pos.mul_mul_conjTranspose_same (kraus v m)).trace_nonneg

theorem reduced (X : CMatrix T) : ∑ m, record v X m = A.map X := by
  have he := (outputChannel_slices v.iso).symm.trans (congrArg Channel.map v.realizes)
  exact DFunLike.congr_fun he X

theorem probabilities_sum (ρ : State T) : ∑ m, probability v ρ m = 1 := by
  simp only [probability, ← Matrix.trace_sum, reduced]
  rw [A.tracePreserving, ρ.trace_eq_one]

variable (W : Matrix.unitaryGroup E ℂ)

theorem rotate_kraus (m : E) :
    kraus (v.rotate W) m = ∑ i, W.val m i • kraus v i := by
  ext y x
  change Dilation.frame (v.rotate W).iso (x,y) m = _
  rw [Dilation.frame_rotate, Matrix.mul_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem rotate_record (X : CMatrix T) (m : E) :
    record (v.rotate W) X m =
      ∑ i, ∑ j, (W.val m i * star (W.val m j)) • (kraus v i * X * (kraus v j)ᴴ) := by
  rw [record, rotate_kraus, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm]

theorem rotate_probability (ρ : State T) (m : E) :
    probability (v.rotate W) ρ m =
      ∑ i, ∑ j, W.val m i * star (W.val m j) * (kraus v i * ρ.matrix * (kraus v j)ᴴ).trace := by
  simp only [probability, rotate_record, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

theorem cancellation (X : CMatrix T) :
    (∑ i, ∑ j, (∑ m, W.val m i * star (W.val m j)) •
      (kraus v i * X * (kraus v j)ᴴ)) = A.map X := by
  rw [← reduced (v.rotate W) X]
  simp only [rotate_record, Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m i => ∑ j, (W.val m i * star (W.val m j)) •
      (kraus v i * X * (kraus v j)ᴴ))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end

end QuantumSwitch.Counting
