import Paper.Threshold.Control
import QuantumSwitch.QueryComplexity.Switch

/-! # One named slot per channel, in the order selected by the measurement -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Paper.Threshold

abbrev ports (T : Register) := fun _ : Slots 1 1 => Ports.endomorphism T

def first : Fin 2 → Slots 1 1 := fun i => if i = 0 then .inl 0 else .inr 0
def second : Fin 2 → Slots 1 1 := fun i => if i = 0 then .inr 0 else .inl 0

theorem disjoint (i : Fin 2) : Disjoint ({first i} : Finset _) {second i} := by
  fin_cases i <;> simp [first,second]

theorem names (i : Fin 2) : ({first i} : Finset _) ∪ {second i} = Finset.univ := by
  ext x
  rcases x with j | j <;> fin_cases j <;> fin_cases i <;> simp [first,second]

def branch (T : Register) (i : Fin 2) : Circuit (ports T) T T.controlled Finset.univ :=
  (((Circuit.call (ports T) (first i)).seq
    (Circuit.call (ports T) (second i)) (disjoint i)).castSlots (names i)).post
    (Z := T.controlled) (write T i)

def circuit (T : Register) : SwitchCircuit T 1 1 :=
  Circuit.branch (measure T) (branch T)

variable {T : Register}

theorem branch_apply (i : Fin 2) (F : Circuit.Filling (ports T)) (X : CMatrix T) :
    (branch T i).run F X = (write T i).map (F (second i) (F (first i) X)) := by
  rw [branch,Circuit.run_post,Circuit.run_castSlots,Circuit.run_seq,Circuit.run_call,Circuit.run_call]
  rfl

theorem output (A B : Channel T T) (X : CMatrix (Fin 2 × T)) :
    (SwitchCircuit.output (circuit T) A B).map X =
      (Wires.dephase Prod.fst).map ((qSwitch A B).map X) := by
  let F : Circuit.Filling (ports T) := fun s => (Sum.elim (fun _ => A) (fun _ => B) s).map
  change (circuit T).run F X = _
  rw [circuit,Circuit.run,LinearMap.sum_apply,Fin.sum_univ_two]
  simp only [LinearMap.comp_apply,measure,read_apply]
  rw [branch_apply (T := T) 0 F,branch_apply (T := T) 1 F]
  change (write T 0).map (B.map (A.map (controlBlock X 0 0))) +
    (write T 1).map (A.map (B.map (controlBlock X 1 1))) = _
  rw [← qSwitch_block_zero,← qSwitch_block_one]
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.add_apply,write_entry,write_entry,Wires.dephase_entry]
  fin_cases a <;> fin_cases b <;> simp

end QuantumSwitch.Paper.Threshold
