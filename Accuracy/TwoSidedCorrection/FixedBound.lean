import Accuracy.TwoSidedCorrection.IdealSwitch
import Accuracy.TwoSidedCorrection.PortResource

/-!
# Fixed-dilation channel estimate at the end of S4

The program size and every operation of the readout are fixed before
the two channels are chosen. The logical records can be discarded by
the same known postprocessing for all dilations.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix QIT Wires Program Ports Auxiliary Routing
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

structure Setup (T : Type) [Fintype T] [DecidableEq T] (k n L : ℕ) where
  read : Readout T k (L : ℝ)⁻¹ profileScale
  positive : 0 < L
  count : n = earlyCount (Fintype.card T) L
  ports : k+1 ≤ (2 * Fintype.card T ^ 2 - Fintype.card T) * L
  small : gramCoefficient (8192 * profileScale ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2

variable {T A E : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E] [Nonempty E]
  {k n L : ℕ}

theorem setup_exists (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] {L : ℕ}
    (hL : 84 ≤ L) (hp : profileScale * (L : ℝ)⁻¹ ≤ 1/4)
    (hs : gramCoefficient (8192 * profileScale ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2) :
    ∃ k n : ℕ, Nonempty (Setup T k n L) := by
  obtain ⟨k,hk,⟨R⟩⟩ := port_resource T hL hp
  exact ⟨k, earlyCount (Fintype.card T) L, ⟨⟨R,by omega,rfl,hk,hs⟩⟩⟩

def errorCoefficient : ℝ := 2 * readoutCoefficient profileScale

namespace Setup

set_option synthInstance.maxSize 4096 in
def pureIso (s : Setup T k n L) (U : ReferenceIsometry T (T × A))
    (V : ReferenceIsometry T (T × E)) :
    ReferenceIsometry (Fin 2 × T) ((Fin 2 × Logical T A E) × Hidden k n T A E) where
  matrix := Routing.pure n L s.read U.matrix V.matrix
  isometry := pure_iso s.read s.positive s.count s.small U.isometry V.isometry

set_option synthInstance.maxSize 4096 in
def fixed (s : Setup T k n L) (U : ReferenceIsometry T (T × A))
    (V : ReferenceIsometry T (T × E)) : Channel (Fin 2 × T) (Fin 2 × T) :=
  (forget T A E).comp (s.pureIso U V).outputChannel

set_option synthInstance.maxSize 4096 in
theorem fixed_bound (s : Setup T k n L) {Φ Ψ : Channel T T} (U : Dilation Φ A) (V : Dilation Ψ E) :
    CompleteBound (s.fixed U.iso V.iso) (qSwitch Φ Ψ) (errorCoefficient * (L : ℝ)⁻¹ ^ 3) := by
  have hb := projected_bound (s.pureIso U.iso V.iso) (logicalIso U.iso V.iso)
    (common_normalized s.read.normalized U.iso.isometry V.iso.isometry)
  rw [fixed, ← exact_switch U V]
  refine (hb.post _).mono ?_
  rw [errorCoefficient, mul_assoc]
  exact mul_le_mul_of_nonneg_left (common_bound s.read s.positive s.count s.small
    U.iso.isometry V.iso.isometry) zero_le_two

end Setup

end

end QuantumSwitch.Accuracy.TwoSided
