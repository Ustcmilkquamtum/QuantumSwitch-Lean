import Accuracy.Optimal.Shared.ProgramTilt
import Accuracy.Optimal.Precision.Channel

/-!
# The exact Gram matrix of the shifted star emission

On the chosen direction a tilt of 1/13 increases squared mass by
1/12. This equals a one-third helper frequency times damping 1/4.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

theorem gram_shift (g : Bit) (hw : lengthSq w = 1) :
    (groupShift g w (1/13))ᴴ * groupShift g w (1/13) =
      1 + (1/12:ℝ) • ray (inc k g *ᵥ w) := by
  have hv : lengthSq (inc k g *ᵥ w) = 1 :=
    (lengthSq_iso _ (inc_gram g k) w).trans hw
  have hp := damp_posDef hv.le (by norm_num : (0:ℝ) ≤ 1/13) (by norm_num)
  rw [groupShift,invRoot_adjoint,invRoot,CFC.sqrt_mul_sqrt_self _ hp.inv.posSemidef.nonneg,
    damp_inverse hv.le (by norm_num) (by norm_num),hv]
  norm_num

def columnM (U : CMatrix (Data k)) (j : Data k) := fun i => U i j

theorem column_product (U : CMatrix (Data k)) (i j : Data k) :
    overlap (columnM U i) (columnM U j) = (Uᴴ * U) i j := by
  simp [overlap,columnM,Matrix.mul_apply]

theorem shifted_column (U : Basis k) (g : Bit) (hw : lengthSq w = 1)
    (i j : Data k) :
    overlap (columnM (U.val * groupShift g w (1/13)) i)
        (columnM (U.val * groupShift g w (1/13)) j) =
      (1 : CMatrix (Data k)) i j +
        (1/12:ℂ) * (if i.1 = g ∧ j.1 = g then ray w i.2 j.2 else 0) := by
  rw [column_product,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.one_mul,gram_shift g hw,
    Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
  have hu (x : Data k) : (inc k g *ᵥ w) x = if x.1 = g then w x.2 else 0 := by
    rcases x with ⟨a,x⟩
    simp [inc,mulVec,dotProduct,ite_and,ite_mul]
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,hu]
  split_ifs <;> simp_all only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    mul_zero,zero_mul,star_zero] <;> grind

def starPart (U : CMatrix (Data k)) (u : Code k K) : Port k K → ℂ :=
  if u.2.1 = 0 then 0 else embed u.1 3 (columnM U u.2.2)

def freshCore (F : Frames k K) (U : CMatrix (Data k)) : Active k K :=
  Sum.elim (fun i => coreB F (.inl i))
    (fun _ => Matrix.of fun y u => bell 2 * starPart U u y)

theorem core_unit (F : Frames k K) : freshCore F F.U.val = coreB F := rfl


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
