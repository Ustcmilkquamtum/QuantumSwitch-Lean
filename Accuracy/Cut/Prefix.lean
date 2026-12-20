import QuantumSwitch.Circuits.Comb
import QuantumSwitch.QueryComplexity.Switch

/-!
# Cutting an adaptive history at the first query to the second label

Each fixed classical history before the cut is a sequence of Kraus
operators and queries to the first label. Memory crossing the cut is left
quantum. The channel after the cut can depend on both labels and on the
history. No common length or branchwise trace preservation is assumed.
-/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut

inductive Prefix (T : Register) : Register → Register → Type 1 where
  | done {X : Register} : Prefix T X X
  | pre {X Z Y : Register} (U : Matrix Z X ℂ) (next : Prefix T Z Y) : Prefix T X Y
  | call {R Y : Register} (next : Prefix T (T.tensor R) Y) : Prefix T (T.tensor R) Y

variable {T X Y Z : Register}

namespace Prefix

def len {X Y : Register} (p : Prefix T X Y) : ℕ :=
  match p with
  | done => 0
  | pre _ d => d.len
  | call d => d.len + 1

def run {X Y : Register} (p : Prefix T X Y) (A : MatrixMap T T) : MatrixMap X Y :=
  match p with
  | done => LinearMap.id
  | pre U d => (d.run A).comp (Comb.lift U)
  | @call _ R _ d => (d.run A).comp (MatrixMap.kron A (Channel.idChannel R).map)

theorem empty_run (p : Prefix T X Y) (h : p.len = 0) (A A' : MatrixMap T T) :
    p.run A = p.run A' := by
  induction p with
  | done => rfl
  | pre U d ih => rw [run, run, ih h]
  | call => simp [len] at h

end Prefix

structure Stop (T X Y : Register) where
  R : Register
  before : Prefix T X (T.tensor R)
  after : Channel T T → Channel T T → Channel (T × R) Y

namespace Stop

def first (d : Stop T X Y) (B : Channel T T) : Channel (T × d.R) (T × d.R) :=
  B.prod (Channel.idChannel d.R)

def suffix (d : Stop T X Y) (A B : Channel T T) : Channel (T × d.R) Y :=
  (d.after A B).comp (d.first B)

def run (d : Stop T X Y) (A B : Channel T T) : MatrixMap X Y :=
  (d.suffix A B).map.comp (d.before.run A.map)

def pre (d : Stop T Z Y) (U : Matrix Z X ℂ) : Stop T X Y :=
  ⟨d.R, .pre U d.before, d.after⟩

def call {R : Register} (d : Stop T (T.tensor R) Y) : Stop T (T.tensor R) Y :=
  ⟨d.R, .call d.before, d.after⟩

theorem run_trace (d : Stop T X Y) (A B : Channel T T) (ρ : CMatrix X) :
    (d.run A B ρ).trace = (d.before.run A.map ρ).trace :=
  (d.suffix A B).tracePreserving _

theorem run_pre (d : Stop T Z Y) (U : Matrix Z X ℂ) (A B : Channel T T) :
    (d.pre U).run A B = (d.run A B).comp (Comb.lift U) := rfl

theorem run_call {R : Register} (d : Stop T (T.tensor R) Y) (A B : Channel T T) :
    d.call.run A B =
      (d.run A B).comp (MatrixMap.kron A.map (Channel.idChannel R).map) := rfl

end Stop

end QuantumSwitch.Accuracy.Cut
