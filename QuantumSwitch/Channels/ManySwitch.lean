import QuantumSwitch.Channels.OrderTrace
import QIT.Channels.Diamond

/-! # The complete channel for a coherent control of all orders -/

open QIT
noncomputable section
namespace QuantumSwitch.Orders.Enumeration

variable {L T : Type} [Fintype L] [DecidableEq L]
  [Fintype T] [DecidableEq T] [Nonempty T]

/-- All orders use the same tuple of Kraus indices. -/
def manySwitch (e : Enumeration L) (A : L → Channel T T) :
    Channel (Equiv.Perm L × T) (Equiv.Perm L × T) where
  map := MatrixMap.ofKraus (fun k : L → T × T => e.controlled (pick (fun i => (A i).kraus) k))
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := e.trace_preserving (fun i => (A i).kraus) (fun i => by
    rw [← (A i).map_eq_ofKraus]
    exact (A i).tracePreserving)
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

/-- Each channel may be expanded using any convenient Kraus representation. -/
theorem map_manySwitch (e : Enumeration L) (A : L → Channel T T) {I : L → Type}
    [∀ i, Fintype (I i)] (K : ∀ i, I i → CMatrix T)
    (hK : ∀ i, (A i).map = MatrixMap.ofKraus (K i)) :
    (e.manySwitch A).map = MatrixMap.ofKraus
      (fun k : ∀ i, I i => e.controlled (fun i => K i (k i))) :=
  KrausTensor.congr (fun i => (A i).kraus) K
    (fun i => (A i).map_eq_ofKraus.symm.trans (hK i)) e.amplitude

end QuantumSwitch.Orders.Enumeration
