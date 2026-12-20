import QuantumSwitch.Circuits.Named.Normalize
import QuantumSwitch.Circuits.Single

/-!
# Early termination and unused query budgets

The bounded grammar permits a terminal channel at any remaining inventory.
Its completion consumes each unused name on a separate dummy input. While
the output of such a query is discarded, the entire live input is held as
quantum memory. No unitality or independence of the other slots is needed.
-/

open QIT
noncomputable section
namespace QuantumSwitch

open Circuit

/-- A circuit with a per-history upper bound specified by the original
set of names. The only change is that a leaf can occur before exhaustion. -/
inductive Bounded {S : Type} [DecidableEq S] (p : S → Ports) :
    Register → Register → Finset S → Type 1 where
  | finish {X Y : Register} {Ω : Finset S} (D : Channel X Y) : Bounded p X Y Ω
  | query {Y : Register} {Ω : Finset S} (s : S) (unused : s ∉ Ω) (R : Register)
      (next : Bounded p ((p s).output.tensor R) Y Ω) :
      Bounded p ((p s).input.tensor R) Y (insert s Ω)
  | branch {X Y : Register} {Ω : Finset S} {ι : Type} [Fintype ι]
      {Z : ι → Register} (M : Instrument X Z) (next : ∀ i, Bounded p (Z i) Y Ω) :
      Bounded p X Y Ω

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

namespace Bounded

def run {X Y : Register} {Ω : Finset S} (c : Bounded p X Y Ω)
    (A : Filling p) : MatrixMap X Y :=
  match c with
  | finish D => D.map
  | query s _ R next => (next.run A).comp (extend R (A s))
  | branch M next => ∑ i, ((next i).run A).comp (M.op i)

def discard (s : S) (hs : s ∉ Ω) (τ : State (p s).input)
    (c : Circuit p X Y Ω) : Circuit p X Y (insert s Ω) :=
  (Circuit.query s hs X
    (c.pre (X := (p s).output.tensor X) (Channel.traceOutLeft (p s).output X))).pre
      (X := X) (insertDummy X τ)

theorem run_discard (s : S) (hs : s ∉ Ω) (τ : State (p s).input)
    (c : Circuit p X Y Ω) (A : Filling p) (h : MatrixMap.IsTracePreserving (A s)) :
    (discard s hs τ c).run A = c.run A := by
  apply LinearMap.ext
  intro ρ
  rw [discard,run_pre,Circuit.run,run_pre,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply]
  exact congrArg (c.run A) (dummy_return τ (A s) h ρ)

theorem pad (hp : ∀ s, Nonempty (p s).input) (D : Channel X Y) (Ω : Finset S) :
    ∃ d : Circuit p X Y Ω, ∀ A : Filling p, (∀ s, MatrixMap.IsTracePreserving (A s)) →
      d.run A = D.map := by
  induction Ω using Finset.induction_on with
  | empty => exact ⟨.finish D, fun _ _ => rfl⟩
  | @insert s Ω hs ih =>
    obtain ⟨d,hd⟩ := ih
    let τ := QIT.Classical.basisState (Classical.choice (hp s))
    exact ⟨discard s hs τ d, fun A h => (run_discard s hs τ d A (h s)).trans (hd A h)⟩

theorem complete (hp : ∀ s, Nonempty (p s).input) (c : Bounded p X Y Ω) :
    ∃ d : Circuit p X Y Ω, ∀ A : Filling p, (∀ s, MatrixMap.IsTracePreserving (A s)) →
      d.run A = c.run A := by
  induction c with
  | finish D => exact pad hp D _
  | query s hs R next ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.query s hs R d,fun A h => by rw [Circuit.run,run,hd A h]⟩
  | branch M next ih =>
    choose d hd using ih
    refine ⟨.branch M d, fun A h => ?_⟩
    rw [Circuit.run,run]
    exact Finset.sum_congr rfl fun i _ => by rw [hd i A h]

theorem complete_named (hp : ∀ s, Nonempty (p s).input) (c : Bounded p X Y Ω) :
    ∃ d : Named p X Y Ω, ∀ A : Filling p, (∀ s, MatrixMap.IsTracePreserving (A s)) →
      d.run A = c.run A := by
  obtain ⟨b,hb⟩ := complete hp c
  obtain ⟨d,hd⟩ := b.exists_named
  exact ⟨d,fun A h => (hd A).trans (hb A h)⟩

end Bounded

theorem Circuit.as_bounded (c : Circuit p X Y Ω) :
    ∃ d : Bounded p X Y Ω, ∀ A, d.run A = c.run A := by
  induction c with
  | finish D => exact ⟨.finish D,fun _ => rfl⟩
  | query s hs H next ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.query s hs H d,fun A => by rw [run,Bounded.run,hd A]⟩
  | branch M next ih =>
    choose d hd using ih
    refine ⟨.branch M d, fun A => ?_⟩
    rw [run,Bounded.run]
    exact Finset.sum_congr rfl fun i _ => by rw [hd]

end QuantumSwitch
