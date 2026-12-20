import QIT.Core.Channel

/-!
# Finite adaptive circuits with named queries

The inventory is a finite *set of names*, even if all the names are later
filled with the same channel. An instrument can branch into different memory
spaces. A query is a separate constructor, so the next name can depend on
the entire preceding branch. A branch is summed as a CP map, never as an
amplitude. A leaf can only occur at empty inventory.

Sources: arXiv:2611.10615v5, Supplemental Material S1.B–C and S2.A.
-/

open QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch

/-- A choice of basis for a finite register. No uniform bound is imposed
on its dimension. -/
structure Register where
  basis : Type
  [finite : Fintype basis]
  [eqDec : DecidableEq basis]

attribute [instance] Register.finite Register.eqDec
instance : CoeSort Register Type := ⟨Register.basis⟩

namespace Register

abbrev of (α : Type) [Fintype α] [DecidableEq α] : Register := ⟨α⟩
abbrev dim (n : ℕ) : Register := of (Fin n)
abbrev tensor (A B : Register) : Register := of (A × B)
abbrev controlled (T : Register) : Register := tensor (dim 2) T

end Register

/-- Each measurement outcome may have its own output memory.
Normalization is an equality of linear functionals on all input matrices. -/
structure Instrument {ι : Type} [Fintype ι] (X : Register) (Y : ι → Register) where
  op : ∀ i, MatrixMap X (Y i)
  cp : ∀ i, MatrixMap.IsCompletelyPositive (op i)
  total : ∀ ρ : CMatrix X, ∑ i, (op i ρ).trace = ρ.trace

/-- The input and output ports of a named slot. -/
structure Ports where
  input : Register
  output : Register

abbrev Ports.endomorphism (T : Register) : Ports := ⟨T, T⟩

/-- Finite circuits with classical control of order. The indices are the
remaining input register, the ultimate output register and the unused names.
A single instrument describes a known gate when the outcome type is Unit. -/
inductive Circuit {S : Type} [DecidableEq S] (p : S → Ports) :
    Register → Register → Finset S → Type 1 where
  | finish {X Y : Register} (D : Channel X Y) : Circuit p X Y ∅
  | query {Y : Register} {Ω : Finset S} (s : S) (unused : s ∉ Ω) (R : Register)
      (next : Circuit p ((p s).output.tensor R) Y Ω) :
      Circuit p ((p s).input.tensor R) Y (insert s Ω)
  | branch {X Y : Register} {Ω : Finset S} {ι : Type} [Fintype ι]
      {Z : ι → Register} (M : Instrument X Z) (next : ∀ i, Circuit p (Z i) Y Ω) :
      Circuit p X Y Ω

namespace Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

abbrev Filling {S : Type} (p : S → Ports) := ∀ s, MatrixMap (p s).input (p s).output
abbrev Boxes {S : Type} (p : S → Ports) := ∀ s, Channel (p s).input (p s).output

/-- Linear extension to independent, possibly nonphysical slot fillings. -/
def run {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (A : Filling p) : MatrixMap X Y :=
  match c with
  | finish D => D.map
  | query s _ R next =>
      (next.run A).comp (MatrixMap.kron (A s) (Channel.idChannel R).map)
  | branch M next => ∑ i, ((next i).run A).comp (M.op i)

/-- A finite sum of CP maps is CP. -/
theorem cp_sum {ι : Type} [Fintype ι] (L : ι → MatrixMap X Y)
    (h : ∀ i, MatrixMap.IsCompletelyPositive (L i)) :
    MatrixMap.IsCompletelyPositive (∑ i, L i) := by
  have e : MatrixMap.choi (∑ i, L i) = ∑ i, MatrixMap.choi (L i) := by
    ext r t
    simp only [MatrixMap.choi, LinearMap.sum_apply, Matrix.sum_apply]
  rw [MatrixMap.IsCompletelyPositive, e]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => h i)

/-- CP for independent CP fillings, without assuming trace preservation. -/
theorem run_cp (c : Circuit p X Y Ω) (A : Filling p)
    (h : ∀ s, MatrixMap.IsCompletelyPositive (A s)) :
    MatrixMap.IsCompletelyPositive (c.run A) := by
  induction c with
  | finish D => exact D.completelyPositive
  | query s _ R next ih =>
    exact MatrixMap.isCompletelyPositive_comp _ _ ih
      (MatrixMap.isCompletelyPositive_kron _ _ (h s) (Channel.idChannel R).completelyPositive)
  | branch M next ih =>
    exact cp_sum _ (fun i => MatrixMap.isCompletelyPositive_comp _ _ (ih i) (M.cp i))

/-- Determinism follows by summing the instrument at each internal node. -/
theorem run_tp (c : Circuit p X Y Ω) (A : Filling p)
    (h : ∀ s, MatrixMap.IsTracePreserving (A s)) :
    MatrixMap.IsTracePreserving (c.run A) := by
  induction c with
  | finish D => exact D.tracePreserving
  | query s _ R next ih =>
    exact MatrixMap.isTracePreserving_comp _ _ ih
      (MatrixMap.isTracePreserving_kron _ _ (h s) (Channel.idChannel R).tracePreserving)
  | branch M next ih =>
    intro ρ
    rw [run, LinearMap.sum_apply, Matrix.trace_sum]
    exact (Finset.sum_congr rfl fun i _ => ih i (M.op i ρ)).trans (M.total ρ)

/-- The output is a deterministic channel for all independent CPTP fillings. -/
def channel (c : Circuit p X Y Ω) (A : Boxes p) : Channel X Y where
  map := c.run (fun s => (A s).map)
  completelyPositive := c.run_cp _ (fun s => (A s).completelyPositive)
  tracePreserving := c.run_tp _ (fun s => (A s).tracePreserving)
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (c.run_cp _ (fun s => (A s).completelyPositive))

/-- Only slots in the inventory influence the output. -/
theorem run_congr (c : Circuit p X Y Ω) {A B : Filling p}
    (h : ∀ s ∈ Ω, A s = B s) : c.run A = c.run B := by
  induction c with
  | finish _ => rfl
  | query s _ R next ih =>
    rw [run, run, ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
      h s (Finset.mem_insert_self _ _)]
  | branch M next ih =>
    rw [run, run]
    exact Finset.sum_congr rfl (fun i _ => by rw [ih i h])

end Circuit
end QuantumSwitch
