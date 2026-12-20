import Accuracy.Lower.Frame.Correlation
import Accuracy.Lower.Frame.ProjectionD

/-!
# Compressed outputs and the derivative of the selected physical space

Multiplication by the derivative of the physical projection implements
a matrix unit on the returned compressed register. The projection of
the other colour sees only the output error.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n}

def compress (C : Protocol k n) (b : Bit) (V : Basis k) (c : Bit) :=
  outMap C (Private k) (Fin k) (Q b V c)ᴴ

def residual (C : Protocol k n) (b : Bit) (V : Basis k) (c : Bit) (v : State C) :=
  v - inFrame C b V c v

theorem compress_bound (b : Bit) (V : Basis k) (c : Bit) (v : State C) :
    weight (compress C b V c v) ≤ weight v := by
  simpa only [one_mul, compress] using outMap_bound (C := C) (Q_adjoint_bound b V c) v

theorem compress_pair (b : Bit) (V : Basis k) (c : Bit) (u v : State C) :
    overlap (compress C b V c u) (compress C b V c v) =
      overlap (inFrame C b V c u) v := by
  rw [compress, outMap_pair, outMap_comp, Matrix.conjTranspose_conjTranspose]
  rfl

theorem residual_weight_eq (b : Bit) (V : Basis k) (c : Bit) (v : State C) :
    weight (residual C b V c v) = weight v - weight (compress C b V c v) := by
  apply Complex.ofReal_injective
  have he : overlap v (inFrame C b V c v) = overlap (inFrame C b V c v) v := by
    rw [inFrame, outMap_pair, proj_adjoint]
  have hi : overlap (inFrame C b V c v) (inFrame C b V c v) =
      overlap (inFrame C b V c v) v := by
    rw [inFrame, outMap_pair, outMap_comp, proj_adjoint, proj_sq]
  rw [Complex.ofReal_sub, ← overlap_self, ← overlap_self v, ← overlap_self,
    residual, overlap_sub_left, overlap_sub_right, overlap_sub_right, compress_pair,
    he, hi, sub_self, sub_zero]

theorem residual_project (b : Bit) (V : Basis k) {c d : Bit} (hcd : c ≠ d) (v : State C) :
    inFrame C b V c v = inFrame C b V c (residual C b V d v) := by
  rw [residual, map_sub, inFrame, inFrame, outMap_comp, proj_zero b V hcd, outMap_zero,
    sub_zero]

theorem inFrame_bound (b : Bit) (V : Basis k) (c : Bit) (v : State C) :
    weight (inFrame C b V c v) ≤ weight v := by
  simpa only [one_mul, inFrame] using outMap_bound (C := C) (proj_bound b V c) v

theorem bridge_pair (b : Bit) (V : Basis k) (c d : Bit) (p : Pair k) (u v : State C) :
    overlap (outMap C (Private k) (Fin k) (bridge b V d c p.swap) u) v =
      overlap (compress C b V c u)
        (endOut C (unitEntry p) (compress C b V d v)) := by
  rw [compress, compress, endOut, outMap_pair, outMap_pair, outMap_comp, outMap_comp,
    returned_adjoint, unit_adjoint, Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose,
    bridge, Matrix.mul_assoc]

theorem endOut_part (D : CMatrix (Pair k)) (l : Pair k) (v : State C) :
    endOut C (part D l) v = ∑ r, D r l • endOut C (unitEntry r) v := by
  funext ⟨a,h,z,b,t,c,i⟩
  rw [endOut_apply, Finset.sum_apply, Fintype.sum_prod_type]
  have he (r : Pair k) := endOut_apply (unitEntry r) v a h z b t c i
  simp only [Pi.smul_apply, smul_eq_mul, he]
  simp [unitEntry, part, ite_and, ite_mul]

namespace Location

theorem compressed_L (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (D : CMatrix (Pair k)) (l : Pair k) (b : Bit) (V : Basis k) (a : Bit)
    (v : State C) :
    compress C b V a (L C B A c d I rev D l v) =
      L C B A c d I rev D l (compress C b V a v) :=
  (L_out (C := C) B A c d I rev D l (Q b V a)ᴴ v).symm

theorem projection_L (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (D : CMatrix (Pair k)) (l : Pair k) (b : Bit) (V : Basis k) (a : Bit)
    (v : State C) :
    inFrame C b V a (L C B A c d I rev D l v) =
      L C B A c d I rev D l (inFrame C b V a v) :=
  (L_out (C := C) B A c d I rev D l (proj b V a) v).symm

end Location
end QuantumSwitch.Accuracy.Lower.Frame
