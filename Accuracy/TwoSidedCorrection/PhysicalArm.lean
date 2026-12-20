import Accuracy.TwoSidedCorrection.PhysicalZero
import Accuracy.TwoSidedCorrection.RecordAlignment
import Accuracy.TwoSidedCorrection.ArmPair

/-!
# One common dilation of the two controlled arms

This gives pointwise equality of the complete Kraus operators, before
taking any sums. In particular it covers the off-diagonal control blocks.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open QIT Auxiliary Program Ports Wires
open scoped Kronecker

noncomputable section

abbrev MemoryA (k n : ℕ) (T : Type) := MemoryA₀ k n T ⊕ MemoryA₁ k n T
abbrev MemoryB (k n : ℕ) (T : Type) := MemoryB₀ k n T ⊕ MemoryB₁ k n T

variable {k n L : ℕ} {T A E : Type} [Fintype T] [Fintype A] [Fintype E]
  [DecidableEq T] [DecidableEq A] [DecidableEq E] [Nonempty T]

def earlyOp (V : Matrix (T × E) T ℂ) (e : Words n E) :=
  spectator (Fin 2) (single T (sample V e))

set_option synthInstance.maxSize 4096 in
def physicalArm (s : Setup T k n L) (E : Type) [Fintype E] [DecidableEq E] :
    Arm (Fin 2 × T × EarlyInput n T) (Fin 2 × Output k n T E) (Receivers k T) T
      (T × LateOutput n T E) (MemoryA k n T) (MemoryB k n T) :=
  Arm.pair (zeroArm s E) (oneArm s E)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem arm_joint (s : Setup T k n L) (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ)
    (a : Words (k+1) A) (e : Words n E) :
    (physicalArm s E).fill (powerSlice U a) (liveRun n V) * earlyOp V e =
      gate ((zeroBranch n s.read U V).submatrix (jointRow a e) id)
        ((oneBranch n L s.read U V).submatrix (jointRow a e) id) := by
  rw [physicalArm, Arm.pair_fill, earlyOp, spectator, ← gate_same, gate_mul,
    zero_private, one_private]

theorem slice_mul {α β γ δ : Type} [Fintype β] (X : Matrix (γ × δ) β ℂ)
    (Y : Matrix β α ℂ) (u : δ) : slice X u * Y = slice (X * Y) u := rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
theorem aligned_kraus (s : Setup T k n L) (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ)
    (p : PhysicalIndex k n T A E) :
    let q := align k n T A E p
    slice (ReferenceIsometry.ofEquiv (expose k n T E)).matrix p.2 *
      ((physicalArm s E).fill (powerSlice U p.1.2) (liveRun n V) * earlyOp V p.1.1) =
    slice (ReferenceIsometry.ofEquiv (logicalOrder T A E)).matrix q.2 *
      slice (Routing.pure n L s.read U V) q.1 := by
  intro q
  rw [slice_mul, slice_mul, arm_joint]
  ext ⟨c,x⟩ ⟨d,y⟩
  rw [slice_apply, rewire_mul_apply, slice_apply, rewire_mul_apply, slice_apply]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Routing
