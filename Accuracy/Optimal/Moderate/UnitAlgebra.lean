import Accuracy.Optimal.Moderate.UnitLocal

/-! # Matrix-unit identities on the unnormalized private histories -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

def displayAt (E : Ensemble M C) (r : E.Index) : Flow M C →ₗ[ℂ] E.Output r :=
  (wire C _).toLinearMap.comp ((E.part r).comp (see E))

theorem display_weight (E : Ensemble M C) (F : Flow M C) :
    weight (F E) = ∑ r, weight (displayAt E r F) := by
  rw [E.split_weight]
  exact Finset.sum_congr rfl fun r _ => (wave_weight _ _).symm

theorem display_overlap (E : Ensemble M C) (F G : Flow M C) :
    overlap (F E) (G E) = ∑ r, overlap (displayAt E r F) (displayAt E r G) := by
  rw [E.split_pair]
  exact Finset.sum_congr rfl fun r _ => (wave_overlap _ _ _).symm

theorem display_ext (h : ∀ E : Ensemble M C, ∀ r, displayAt E r F = displayAt E r G) :
    F = G :=
  funext fun E => Ensemble.point_ext fun r => (wire C _).injective (h E r)

theorem display_unit (E : Ensemble M C) (r : E.Index) (F : Flow M C)
    (i : Site n) (p : Pair k) :
    displayAt E r (unit i p F) = cell i p.1 p.2 (displayAt E r F) :=
  unit_wire i p (E.part r (F E))

theorem display_gate (E : Ensemble M C) (r : E.Index) (F : Flow M C)
    (e : M.Event) (t : Fin n) :
    displayAt E r (gate e t F) =
      if t ∈ E.selected e r then displayAt E r F else 0 := by
  by_cases h : t ∈ E.selected e r <;> simp [displayAt,gate_part,h]

theorem gate_adj (E : Ensemble M C) (e : M.Event) (t : Fin n) (F G : Flow M C) :
    overlap (F E) (gate e t G E) = overlap (gate e t F E) (G E) := by
  rw [E.split_pair,E.split_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gate_part,gate_part]
  split <;> simp [overlap]

theorem gate_idem (e : M.Event) (t : Fin n) (F : Flow M C) :
    gate e t (gate e t F) = gate e t F := by
  apply display_ext
  intro E i
  by_cases h : t ∈ E.selected e i <;> simp [display_gate,h]

theorem unit_adj (E : Ensemble M C) (j : Site n) (p : Pair k) (F G : Flow M C) :
    overlap (F E) (unit j p G E) = overlap (unit j p.swap F E) (G E) := by
  rw [display_overlap E F (unit j p G),display_overlap E (unit j p.swap F) G]
  simp only [display_unit,cell_adjoint,Prod.fst_swap,Prod.snd_swap]

theorem unit_mul (i : Site n) (p q : Pair k) (F : Flow M C) :
    unit i p (unit i q F) = if p.2 = q.1 then unit i (p.1,q.2) F else 0 := by
  apply display_ext
  intro E r
  by_cases h : p.2 = q.1 <;> simp [display_unit,cell_mul,h]

theorem unit_gate (j : Site n) (p : Pair k) (e : M.Event) (s : Fin n) (F : Flow M C) :
    unit j p (gate e s F) = gate e s (unit j p F) := by
  apply display_ext
  intro E r
  by_cases h : s ∈ E.selected e r <;> simp [display_unit,display_gate,h]

theorem gate_comm (e f : M.Event) (s t : Fin n) (F : Flow M C) :
    gate e s (gate f t F) = gate f t (gate e s F) := by
  apply display_ext
  intro E r
  simp only [display_gate]
  split_ifs <;> rfl

theorem unit_comm (h : i ≠ j) (p q : Pair k) (F : Flow M C) :
    unit i p (unit j q F) = unit j q (unit i p F) := by
  apply display_ext
  intro E r
  simp only [display_unit,cell_comm h]

theorem unit_sum (j : Site n) (F : Flow M C) :
    ∑ i, unit j (i,i) F = F := by
  apply display_ext
  intro E r
  simp only [map_sum,display_unit,cell_sum]

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
