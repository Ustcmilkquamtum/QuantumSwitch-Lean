import Accuracy.Optimal.Moderate.PhysicalTiming

/-! # Output matrices commute with the deferred private operations -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

variable [NeZero k]

def terminalOp (C : Protocol k n) (N : CMatrix (Visible k)) : FamilyOp C :=
  fun A _ _ => {
    toFun := terminal C N
    map_add' := by
      intro u v
      funext ⟨x,a,z⟩
      exact congrFun (map_add (outMap C (Private k) (Fin k) N) (entry u x a) (entry v x a)) z
    map_smul' := by
      intro r u
      funext ⟨x,a,z⟩
      exact congrFun (map_smul (outMap C (Private k) (Fin k) N) r (entry u x a)) z }

def after (N : CMatrix (Visible k)) : Module.End ℂ (Flow M C) :=
  uniform M (terminalOp C N)

omit [NeZero k] in
theorem after_part (E : Ensemble M C) (i : E.Index) (N : CMatrix (Visible k)) (F : Flow M C) :
    E.part i (after N F E) = terminal C N (E.part i (F E)) := rfl

theorem after_base (M : Machine k n) (D : Fin n → Geometry k) (N : CMatrix (Visible k))
    (v : State C) :
    after N (Flow.base M v) (finish M C D) =
    Flow.base M (outMap C (Private k) (Fin k) N v) (finish M C D) := by
  apply Ensemble.point_ext
  intro i
  exact (Ensemble.scan_terminal (C := C) M D (Ensemble.chronology n n) i N v).symm

omit [NeZero k] in
theorem after_gate (N : CMatrix (Visible k)) (e : M.Event) (s : Fin n) (F : Flow M C) :
    after N (gate e s F) = gate e s (after N F) := by
  funext E
  apply Ensemble.point_ext
  intro i
  rw [after,uniform_part,gate_part,gate_part,uniform_part]
  split <;> simp

omit [NeZero k] in
theorem after_unit (N : CMatrix (Visible k)) (hj : j ≠ target)
    (p : Pair k) (F : Flow M C) :
    after N (unit j p F) = unit j p (after N F) := by
  funext E
  apply Ensemble.point_ext
  intro i
  simp only [after_part,unit,uniform_part]
  funext ⟨x,a,z⟩
  change entry (terminal _ _ _) x a z = entry (unitEdit _ _ _ _ _) x a z
  rw [terminal_entry]
  rcases j with (_|s)|(_|s)
  · rw [show (Sum.inl none : Site n) = ref from rfl,unit_ref,unit_ref,terminal_entry]
    exact congrFun (outMap_ref (C := C) N (Matrix.single p.1 p.2 1) (entry (E.part i (F E)) x a)) z
  · rw [show (Sum.inl (some s) : Site n) = stored s from rfl,unit_first,unit_first]
    split
    · rw [terminal_entry]
    · rw [map_zero]
  · exact (hj rfl).elim
  · rw [show (Sum.inr (some s) : Site n) = half s from rfl,unit_second,unit_second]
    split
    · rw [terminal_entry]
    · rw [map_zero]

omit [NeZero k] in
theorem after_centered (N : CMatrix (Visible k)) (hj : j ≠ target)
    (p : Pair k) (F : Flow M C) :
    after N (centered j p F) = centered j p (after N F) := by
  rw [centered_apply,centered_apply,map_sub,map_smul,after_unit N hj]

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
