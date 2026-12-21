import Accuracy.Optimal.Moments.SignAxis
import Accuracy.Optimal.Moments.SignSlot

/-! # An arbitrary rephased pattern is again an admissible circuit -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

variable (P : Chain k q)

def twist : Chain k q where
  X := P.X
  start := P.start
  step s V := paint I s (P.step s V)

def split (D : P.Split) : (twist I P).Split where
  slot s := signed I s (D.slot s)
  iso s := isometric I s (D.iso s)
  same s V := by
    change paint I s (P.step s V) = _
    rw [D.same]
    exact (eval I s _ _).symm

theorem back (V : Basis k) (U : CMatrix (Release k)) (B : CMatrix (P.X s.succ)) :
    (twist I P).back s V U B = P.back s V (rotate I s U) B := by
  change (paint I s (P.step s V))ᴴ * (U ⊗ₖ B) * paint I s (P.step s V) =
    (P.step s V)ᴴ * (rotate I s U ⊗ₖ B) * P.step s V
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,rotate,paint,Matrix.of_apply,star_mul',Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem controlled (h : P.Controlled A) : (twist I P).Controlled A := by
  intro u V η hη hη'
  obtain ⟨H⟩ := h u V η hη hη'
  refine ⟨{ value := H.value
            lower := H.lower
            start := H.start
            step := ?_
            cross := ?_ }⟩
  · intro t
    rw [back,rotate_select]
    exact H.step t
  intro t i j he
  rw [back,rotate_unit,Chain.back_smul,H.cross _ _ _ he,smul_zero]
  rfl


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
