import Accuracy.Lower.Frame.PhysicalD
import Accuracy.Lower.Frame.Compressed

/-!
# Integrating a single output-frame direction

Differentiate the compression on the bra and the full trajectory on
the ket. The derivative of the bra projection supplies exactly the
compressed matrix unit. This gives the same identity as first
subtracting the ket residual and integrating its derivative.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n}

theorem inFrame_pair (b : Bit) (V : Basis k) (c : Bit) (u v : State C) :
    overlap (inFrame C b V c u) v = overlap u (inFrame C b V c v) := by
  rw [inFrame, outMap_pair, proj_adjoint]

namespace Location

def reduced (C : Protocol k n) (B A : Location k n) (b c : Bit) : State C :=
  compress C b B.V c (trajectory C (B.family A) b c)

def reply (C : Protocol k n) (B A : Location k n) (b c d : Bit)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) : ℂ :=
  overlap (reduced C B A b c)
    (correlation C B A c d I false D P (reduced C B A b d))

def work (C : Protocol k n) (B A : Location k n) (b c d : Bit)
    (I : Finset (Pair k)) (D : CMatrix (Pair k)) (l r : Pair k) : ℂ :=
  overlap (inFrame C b B.V c (trajectory C (B.family A) b c))
    (L C B A c d I false D l (delta C B A b d c d r)) -
  overlap (inFrame C b B.V c (delta C B A b c d c r.swap) +
      outMap C (Private k) (Fin k) (bridge b B.V d c r.swap)
        (trajectory C (B.family A) b c))
    (L C B A c d I false D l (trajectory C (B.family A) b d))

theorem work_integral [NeZero k] (C : Protocol k n) (B A : Location k n) (b : Bit)
    {c d : Bit} (hcd : c ≠ d) (I : Finset (Pair k)) (D : CMatrix (Pair k)) (l r : Pair k) :
    Integrable (fun V => work C (B.frame V) A b c d I D l r) unitaryHaarMeasure ∧
      (∫ V, work C (B.frame V) A b c d I D l r ∂unitaryHaarMeasure) = 0 := by
  have hf := inFrame_derivative b hcd r (trajectory_deriv C B A b c c d r)
  have hg := (trajectory_deriv C B A b d c d r).comp (L C B A c d I false D l)
  have hu := Haar.integrable (continuous_overlap hf.continuous hg.continuous_first)
  have hv := Haar.integrable (continuous_overlap hf.continuous_second hg.continuous)
  exact ⟨hu.sub hv,(integral_sub hu hv).trans (sub_eq_zero.mpr (hf.ibp hg))⟩

theorem work_eq (C : Protocol k n) (B A : Location k n) (b c d : Bit)
    {I : Finset (Pair k)} (hI : SymmetricMask I) (D : CMatrix (Pair k)) (l r : Pair k) :
    work C B A b c d I D l r =
      overlap (inFrame C b B.V c (trajectory C (B.family A) b c))
        (L C B A c d I false D l (delta C B A b d c d r)) -
      overlap (L C B A d c I false (turn D) l.swap (delta C B A b c d c r.swap))
        (inFrame C b B.V c (trajectory C (B.family A) b d)) -
      overlap (reduced C B A b c)
        (endOut C (unitEntry r) (L C B A c d I false D l (reduced C B A b d))) := by
  rw [work, overlap_add_left,
    inFrame_pair b B.V c (delta C B A b c d c r.swap), projection_L,
    L_adjoint B A c d hI false D l (delta C B A b c d c r.swap),
    bridge_pair, compressed_L, sub_add_eq_sub_sub]
  rfl

end Location
end QuantumSwitch.Accuracy.Lower.Frame
