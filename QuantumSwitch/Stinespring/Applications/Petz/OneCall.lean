import QuantumSwitch.Stinespring.Applications.Petz.Recovery

/-!
# A one-query recovery circuit

Run the unknown product channel on the supplied input and then reset
the first factor. The reset is a fixed channel, independent of both
unknown components.
-/

namespace QuantumSwitch.Petz

open QIT Matrix Wires
open scoped Kronecker

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

theorem trace_product (N : Channel T T) (B : Channel H H) (X : CMatrix (T × H)) :
    partialTraceA ((N.prod B).map X) = B.map (partialTraceA X) := by
  have he : (N.prod B).map X =
      Circuit.extend H N.map (MatrixMap.kron (Channel.idChannel T).map B.map X) := by
    rw [Circuit.extend, MatrixMap.kron_comp_apply_general]
    simp only [idChannel_map, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  rw [he]
  exact (Circuit.trace_out_call N.map N.tracePreserving _).trans
    (MatrixMap.partialTraceA_kron_idChannel_left B.map X)

def reset (H : Type) [Fintype H] [DecidableEq H] (x : T) : Channel (T × H) (T × H) :=
  (((stock (basis x)).prod (Channel.idChannel H)).comp (Program.prepare H)).comp
    (Channel.traceOutLeft T H)

theorem reset_apply (x : T) (X : CMatrix (T × H)) :
    (reset H x).map X = (basis x).matrix ⊗ₖ partialTraceA X := by
  rw [reset, Wires.comp_map, Program.prepare_prod_map, stock_unit]
  rfl

abbrev Wire (T H : Type) [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H] :=
  Register.of (T × H)

abbrev Oracle (T H : Type) [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H] :=
  fun _ : Unit => Ports.endomorphism (Wire T H)

def one (H : Type) [Fintype H] [DecidableEq H] (x : T) :
    Circuit (Oracle T H) (Wire T H) (Wire T H) {()} :=
  (Circuit.call _ ()).post (Z := Wire T H) (reset H x)

theorem one_apply (x : T) (A : Channel (T × H) (T × H)) (X : CMatrix (T × H)) :
    (one H x).run (fun _ => A.map) X = (reset H x).map (A.map X) := by
  rw [one, Circuit.run_post, Circuit.run_call, LinearMap.comp_apply]

/-- Accuracy is required only on the stated support, even for the lower bound. -/
def Implements {Ω : Finset Unit} (x : T) (N : Channel T T)
    (C : Circuit (Oracle T H) (Wire T H) (Wire T H) Ω) [Nonempty H] : Prop :=
  ∀ (U : ReferenceIsometry H H), U.matrix.IsHermitian →
    ∀ X : CMatrix (T × H), supported (N.applyState (basis x)) X →
      C.run (fun _ => (N.prod (Learning.unitary U)).map) X =
        recovery (reference x H) (N.prod (Learning.unitary U)) X

theorem one_implements [Nonempty H] (x : T) (N : Channel T T) :
    Implements x N (one H x) := by
  intro U hU X hX
  rw [one_apply, reset_apply, trace_product, unitary_map, recovery_self_adjoint x N U hU hX]

end

end QuantumSwitch.Petz
