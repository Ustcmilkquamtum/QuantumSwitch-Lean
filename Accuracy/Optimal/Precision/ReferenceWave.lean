import Accuracy.Optimal.Precision.WaveError

/-!
# The rotated single-tag observable
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open World Film Target

namespace Capture

variable {X : Type} [Fintype X] [DecidableEq X] [NeZero k] [NeZero K]
  {n : ℕ} {C : Circuit k K n} (S : Capture C X)
  (G : Geometry k) (O : Angles k K) (a : Tag K)

abbrev run (b c : Bit) := S.wave G O (a,b,c)

abbrev readTop (c : Bit) := (top a).strip c (S.run G O a 0 c).field
abbrev readSide (c : Bit) := (side a).strip c (S.run G O a 0 c).field
abbrev readBack (c : Bit) := (back a).strip c (S.run G O a 1 c).field

def reference (c : Bit) := Film.act (ends X (orient O a c)) (S.readTop G O (0,0) c)

theorem reference_at (c : Bit) (w : World k K) :
    S.reference G O a c w = S.close (Precision.endpoint (orient O a c) (f C G O (frames w) (0,0) c)) := by
  rw [reference,Film.act_at,readTop,run,strip_eq,close_apply]
  rfl

theorem tag_error (c : Bit) (hO : O 0 = 1) {ε : ℝ} (h : Simulates C ε) (hε : 0 ≤ ε) :
    (S.reference G O a c - S.readTop G O a c).mass ≤ 16*ε := by
  rw [mass_sub_symm]
  refine Film.mass_le fun w => ?_
  rw [ContinuousMap.sub_apply,reference_at,readTop,run,strip_eq,← close_sub,close_weight]
  exact h.tags hε G O hO (frames w) a c

def observed {q : ℕ} (D : Marks k q X) :=
  (S.reference G O a 0).duet (Film.act (MarkArray.endpoint D.single) (S.reference G O a 1))

end Capture

end QuantumSwitch.Accuracy.Optimal.Precision
