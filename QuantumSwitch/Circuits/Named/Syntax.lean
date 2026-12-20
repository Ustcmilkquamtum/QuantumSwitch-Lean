import QuantumSwitch.Circuits.Memory

/-!
# QC–CC instruments indexed by the next unused name

At each proper history there is precisely one CP element per remaining
name, with its own memory space. At a complete history there is just one
channel. We also evaluate the circuit on arbitrary linear slot fillings
that may depend on the entire preceding list of names. This tests each
order separately, including when different slots have different ports.
-/

open QIT
noncomputable section
namespace QuantumSwitch

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω Δ : Finset S}

namespace Circuit

abbrev Test (p : S → Ports) := List S → Filling p

def Test.after (A : Test p) (s : S) : Test p := fun h => A (s :: h)

/-- The history parameter is a diagnostic. Ordinary independent slot
fillings are recovered by ignoring that parameter. -/
def test {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (A : Test p) :
    MatrixMap X Y :=
  match c with
  | finish D => D.map
  | query s _ R next => (next.test (A.after s)).comp (extend R (A [] s))
  | branch M next => ∑ i, ((next i).test A).comp (M.op i)

theorem test_castSlots (c : Circuit p X Y Ω) (h : Ω = Δ) (A : Test p) :
    (c.castSlots h).test A = c.test A := by subst Δ; rfl

theorem test_const (c : Circuit p X Y Ω) (A : Filling p) :
    c.test (fun _ => A) = c.run A := by
  induction c with
  | finish => rfl
  | query s _ R next ih => rw [test, run]; exact congrArg (fun L : MatrixMap _ _ => L.comp (extend R (A s))) ih
  | branch M next ih =>
    rw [test, run]
    exact Finset.sum_congr rfl fun i _ => by rw [ih]

end Circuit

/-- The history-indexed syntax of S1.B. All memory, other than the
ordered list of names, is carried by the private registers. -/
inductive Named {S : Type} [DecidableEq S] (p : S → Ports) :
    Register → Register → Finset S → Type 1 where
  | finish {X Y : Register} (D : Channel X Y) : Named p X Y ∅
  | pick {X Y : Register} {Ω : Finset S} (h : Ω.Nonempty) (R : Ω → Register)
      (M : Instrument X (fun s : Ω => (p s).input.tensor (R s)))
      (next : ∀ s : Ω, Named p ((p s).output.tensor (R s)) Y (Ω.erase s)) :
      Named p X Y Ω

namespace Named

def test {X Y : Register} {Ω : Finset S} (c : Named p X Y Ω) (A : Circuit.Test p) :
    MatrixMap X Y :=
  match c with
  | finish D => D.map
  | pick _ R M next =>
    ∑ s, ((next s).test (A.after s)).comp ((Circuit.extend (R s) (A [] s)).comp (M.op s))

def run (c : Named p X Y Ω) (A : Circuit.Filling p) : MatrixMap X Y :=
  c.test (fun _ => A)

def toCircuit {X Y : Register} {Ω : Finset S} (c : Named p X Y Ω) :
    Circuit p X Y Ω :=
  match c with
  | finish D => .finish D
  | pick _ R M next => .branch M fun s =>
    (Circuit.query (p := p) s.val (Finset.notMem_erase _ _) (R s) (next s).toCircuit).castSlots
      (Finset.insert_erase s.property)

theorem test_toCircuit (c : Named p X Y Ω) (A : Circuit.Test p) :
    c.toCircuit.test A = c.test A := by
  induction c generalizing A with
  | finish => rfl
  | pick h R M next ih =>
    rw [toCircuit, Circuit.test, test]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Circuit.test_castSlots, Circuit.test, ih]
    rfl

theorem run_toCircuit (c : Named p X Y Ω) (A : Circuit.Filling p) :
    c.toCircuit.run A = c.run A := by
  rw [← Circuit.test_const, test_toCircuit]
  rfl

theorem exists_finish (c : Named p X Y ∅) :
    ∃ D : Channel X Y, c = finish D := by
  cases c with
  | finish D => exact ⟨D, rfl⟩
  | pick h => simp at h

theorem exists_pick (h : Ω.Nonempty) (c : Named p X Y Ω) :
    ∃ R : Ω → Register, ∃ M : Instrument X (fun s : Ω => (p s).input.tensor (R s)),
      ∃ next : ∀ s : Ω, Named p ((p s).output.tensor (R s)) Y (Ω.erase s),
        c = pick h R M next := by
  cases c with
  | finish => simp at h
  | pick _ R M next => exact ⟨R, M, next, rfl⟩

end Named
end QuantumSwitch
