import Accuracy.TwoSidedCorrection.ChannelMean
import Accuracy.TwoSidedCorrection.PhysicalChannel

/-!
# S4.F, uniform error after the hidden Haar average

The same early channel, receiver channel and final routing are used
for every sample. The pointwise bound can thus be applied under the
integral including an arbitrary external reference.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open QIT Matrix Wires Program
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option synthInstance.maxSize 4096

variable {T E : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype E] [DecidableEq E] [Nonempty E] {k n L : ℕ}

theorem late_mean {Ψ : Channel T T} (v : Dilation Ψ E) (n : ℕ) :
    Mean v (lateChannel n (Yoshida.batch E Ψ (n+1)))
      (fun u => lateChannel n (Yoshida.product u.iso (n+1))) :=
  ⟨Yoshida.process_continuous _ _, Yoshida.process_mean _ _ v⟩

set_option maxHeartbeats 800000 in
theorem arms_mean (s : Setup T k n L) (Φ : Channel T T) {Ψ : Channel T T} (v : Dilation Ψ E) :
    Mean v (processArms s Φ Ψ (Yoshida.batch E Ψ (n+1)))
      (fun u => processArms s Φ Ψ (Yoshida.product u.iso (n+1))) := by
  let a := physicalArm s E
  have h := ((late_mean v n).extend (MemoryB k n T)).pre
    (a.first (earlyChannel n Ψ) (Words.parallel Φ (k+1)))
  exact (h.post (Channel.ofReferenceIsometry a.after)).post (discard k n T E)

set_option maxHeartbeats 600000 in
theorem batch_bound (s : Setup T k n L) (Φ : Channel T T) {Ψ : Channel T T} (v : Dilation Ψ E) :
    CompleteBound (processArms s Φ Ψ (Yoshida.batch E Ψ (n+1))) (qSwitch Φ Ψ)
      (errorCoefficient * (L : ℝ)⁻¹ ^ 3) :=
  (arms_mean s Φ v).bound fun u => product_bound s (Dilation.canonical Φ) u

end

end QuantumSwitch.Accuracy.TwoSided.Routing
