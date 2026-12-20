import QuantumSwitch.Stinespring.Yoshida.Batch
import QuantumSwitch.Channels.Carry

/-!
# A single physical parallel block with a private spectator

Both sides of the batch transformation are explicit channels. The
private permutation register can be combined with any additional memory,
including memories needed by a known program-preparation circuit.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires

noncomputable section

variable {T E X Y R : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Nonempty E] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] {n : ℕ}

def before (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    Channel (Words n T) (TensorPower T n × Perm n) :=
  ((Words.pack T n).prod (Channel.idChannel (Perm n))).comp
    (Channel.ofReferenceIsometry (startIso T n))

def after (T E : Type) [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] [Nonempty E]
    (n : ℕ) : Channel (TensorPower T n × Perm n) (Words n (T × E)) :=
  (Channel.reindex (collect T E n)).comp
    (((recover E n).prod (Channel.idChannel (Words n T))).comp
      ((Channel.reindex (restore T n)).comp
        ((Words.unpack T n).prod (Channel.idChannel (Perm n)))))

theorem batch_decomposition (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
    (A : Channel T T) (n : ℕ) :
    batch E A n =
      (after T E n).comp (((A.tensorPower n).prod (Channel.idChannel (Perm n))).comp
        (before T n)) := by
  rw [batch, grouped, labeled, Words.parallel, prod_id_comp, prod_id_comp]
  rfl

def withPre (F : Channel X (Words n T × R)) :
    Channel X (TensorPower T n × (Perm n × R)) :=
  (Channel.reindex (Equiv.prodAssoc (TensorPower T n) (Perm n) R)).comp
    (((before T n).prod (Channel.idChannel R)).comp F)

def withPost (G : Channel (Words n (T × E) × R) Y) :
    Channel (TensorPower T n × (Perm n × R)) Y :=
  G.comp (((after T E n).prod (Channel.idChannel R)).comp
    (Channel.reindex (Equiv.prodAssoc (TensorPower T n) (Perm n) R).symm))

/-- A user-supplied preprocessing and postprocessing keep arbitrary private
memory R. The only slot in the resulting implementation is the ordinary
tensor-power channel on the n target inputs. -/
theorem physical (A : Channel T T)
    (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y) :
    (withPost G).comp
      (((A.tensorPower n).prod (Channel.idChannel (Perm n × R))).comp (withPre F)) =
      G.comp (((batch E A n).prod (Channel.idChannel R)).comp F) := by
  rw [batch_decomposition, prod_id_comp, prod_id_comp, prod_id_assoc]
  rfl

end

end QuantumSwitch.Yoshida
