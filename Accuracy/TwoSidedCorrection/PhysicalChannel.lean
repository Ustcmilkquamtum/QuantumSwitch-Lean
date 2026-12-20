import Accuracy.TwoSidedCorrection.EarlyChannel
import Accuracy.TwoSidedCorrection.LateChannel

/-!
# The physical fixed-product channel has the claimed common dilation

Early Kraus words, receiver Kraus words and output records are all
summed out. The equality is of channels, so arbitrary references and
coherent control inputs are included.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Wires Program
open scoped Kronecker

noncomputable section

set_option synthInstance.maxSize 4096

variable {k n L : ℕ} {T A E : Type} [Fintype T] [Fintype A] [Fintype E]
  [DecidableEq T] [DecidableEq A] [DecidableEq E] [Nonempty T]

def discard (k n : ℕ) (T E : Type) [Fintype T] [Fintype E] [DecidableEq T] [DecidableEq E] :=
  (ReferenceIsometry.ofEquiv (expose k n T E)).outputChannel

def processArms (s : Setup T k n L) (Φ Ψ : Channel T T)
    (D : Channel (Words (n+1) T) (Words (n+1) (T × E))) : Channel (Fin 2 × T) (Fin 2 × T) :=
  (physicalArm s E).evaluate (earlyChannel n Ψ) (Words.parallel Φ (k+1))
    (discard k n T E) (lateChannel n D)

set_option maxHeartbeats 1000000 in
theorem process_product [Nonempty A] [Nonempty E] (s : Setup T k n L)
    {Φ Ψ : Channel T T} (U : Dilation Φ A) (V : Dilation Ψ E) :
    processArms s Φ Ψ (Yoshida.product V.iso (n+1)) = s.fixed U.iso V.iso := by
  apply channel_eq_of_map_eq
  rw [processArms, late_product, discard,
    Arm.evaluate_kraus _ (early_kraus V n) (parallel_slice U (k+1))
      (outputChannel_slices (ReferenceIsometry.ofEquiv (expose k n T E))),
    Setup.fixed, forget]
  have h := compose_kraus (outputChannel_slices (s.pureIso U.iso V.iso))
    (outputChannel_slices (ReferenceIsometry.ofEquiv (logicalOrder T A E)))
  rw [h]
  exact kraus_align (align k n T A E) (aligned_kraus s U.iso.matrix V.iso.matrix)

set_option maxHeartbeats 500000 in
theorem product_bound [Nonempty A] [Nonempty E] (s : Setup T k n L)
    {Φ Ψ : Channel T T} (U : Dilation Φ A) (V : Dilation Ψ E) :
    CompleteBound (processArms s Φ Ψ (Yoshida.product V.iso (n+1))) (qSwitch Φ Ψ)
      (errorCoefficient * (L : ℝ)⁻¹ ^ 3) := by
  rw [process_product s U V]
  exact s.fixed_bound U V

end

end QuantumSwitch.Accuracy.TwoSided.Routing
