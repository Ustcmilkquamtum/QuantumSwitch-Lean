import Accuracy.Optimal.Moderate.UnitEdit

/-! # Locality of matrix units and previously recorded test flags -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

namespace Flow

variable [NeZero k] {F G H I : Flow M C}

variable {L N : Module.End ℂ (Flow M C)}

def unit (j : Site n) (p : Pair k) : Module.End ℂ (Flow M C) :=
  uniform M (unitEdit C j p)

theorem unit_local {j : Site n} (hj : j ≠ target)
    (hs : ∀ s : Fin n, m ≤ s.val → j ≠ stored s ∧ j ≠ half s) (p : Pair k) :
    Local m (unit (M := M) (C := C) j p) := by
  apply OnPast.locality
  constructor
  · intro A _ _ s U he hu
    rw [vacant_iff,unit_wire,(blank_local s) j (hs s he).1 (hs s he).2,
      (vacant_iff s U).mp hu]
  · intro A B _ _ _ _ s N U he
    have h : LocalAt s (wireStage C s N) := localOp_cell _ _ _
    apply (wire C B).injective
    rw [unit_wire,wire_stage,wire_stage,unit_wire,h j (hs s he).1 (hs s he).2]
  · intro A _ _ s D f U he
    have h : LocalAt s (wireRead C A s D f) := localOp_cell _ _ _
    apply (wire C A).injective
    rw [unit_wire,wire_read,wire_read,unit_wire,h j (hs s he).1 (hs s he).2]
  · exact fun h => h.unit hj p

theorem ref_local (p : Pair k) : Local m (unit (M := M) (C := C) ref p) :=
  unit_local (by simp [ref,target]) (by simp [ref,stored,half]) _

theorem first_local (ht : t.val < m) (p : Pair k) :
    Local m (unit (M := M) (C := C) (stored t) p) :=
  unit_local (by simp [stored,target]) (fun s h => by
    have he : t ≠ s := Fin.ne_of_lt (ht.trans_le h)
    simp [stored,half,he]) _

theorem second_local (ht : t.val < m) (p : Pair k) :
    Local m (unit (M := M) (C := C) (half t) p) :=
  unit_local (by simp [half,target]) (fun s h => by
    have he : t ≠ s := Fin.ne_of_lt (ht.trans_le h)
    simp [stored,half,he]) _

def gate (e : M.Event) (t : Fin n) : Module.End ℂ (Flow M C) :=
  act (fun E i => if t ∈ E.selected e i then 1 else 0)

omit [NeZero k] in
theorem gate_part (e : M.Event) (t : Fin n) (E : Ensemble M C) (i : E.Index) (F : Flow M C) :
    E.part i (gate e t F E) = if t ∈ E.selected e i then E.part i (F E) else 0 := by
  rw [gate,part_act]
  split <;> rfl

theorem gate_local (e : M.Event) (ht : t.val < m) :
    Local m (gate (C := C) e t) := by
  have clear : ∀ {D : Fin n → Geometry k} {r : ℕ} {F : Flow M C},
      m ≤ r → F ∈ coherent M C D r → gate e t F ∈ coherent M C D r := by
    intro D r F a hF s hs
    let E := Ensemble.run M C D s.val
    have ha := hF s hs
    have hn : t ≠ s := Fin.ne_of_lt ((ht.trans_le a).trans_le hs)
    constructor
    · intro i
      have hp := ha.1 i
      rw [gate_part]
      split
      · exact hp
      · rw [map_zero]
        exact ⟨fun _ _ _ => rfl,rfl⟩
    · apply Ensemble.point_ext
      rintro ⟨i,f,j⟩
      have he : t ∈ (E.advance s (D s)).selected e ⟨i,f,j⟩ ↔ t ∈ E.selected e i := by
        simp only [submit]
        split <;> simp [hn]
      rw [gate_part,if_congr he rfl rfl,ha.2,Ensemble.part_passage,
        Ensemble.part_passage,gate_part]
      split
      · rfl
      · exact ((applyX C s (M.op (E.state i) s f j)).comp (readOp C _ s (D s) f)).map_zero.symm
  refine ⟨clear,?_⟩
  intro D b s K F G a hFG
  refine ⟨clear a hFG.left,clear a hFG.right,?_⟩
  intro E i
  rw [gate_part,gate_part]
  split
  · exact hFG.pair i
  · exact fun _ _ => Submodule.zero_mem _

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
