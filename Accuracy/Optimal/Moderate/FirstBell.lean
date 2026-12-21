import Accuracy.Optimal.Moderate.WatchedGram

/-! # The flagged first Bell test and its commutation rules -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

def firstBell (e : M.Event) (t : Fin n) : Module.End ℂ (Flow M C) :=
  (k : ℂ)⁻¹ • ∑ p : Pair k, unit ref p * unit (stored t) p * gate e t

theorem firstBell_apply (e : M.Event) (t : Fin n) (F : Flow M C) :
    firstBell e t F = (k : ℂ)⁻¹ • ∑ p : Pair k, unit ref p (unit (stored t) p (gate e t F)) := by
  simp only [firstBell,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply]

theorem display_firstBell (e : M.Event) (t : Fin n) (E : Ensemble M C)
    (r : E.Index) (F : Flow M C) :
    displayAt E r (firstBell e t F) = if t ∈ E.selected e r then P t (displayAt E r F) else 0 := by
  rw [firstBell_apply]
  by_cases ht : t ∈ E.selected e r
  · simp only [map_smul,map_sum,display_unit,display_gate,ite_eq_left ht,
      Fintype.sum_prod_type,P,link_eq,Fintype.card_fin]
  · simp only [map_smul,map_sum,display_unit,display_gate,ite_eq_right ht,map_zero,
      Finset.sum_const_zero,smul_zero]

theorem firstBell_adj (e : M.Event) (t : Fin n) (E : Ensemble M C) (F G : Flow M C) :
    overlap (F E) (firstBell e t G E) = overlap (firstBell e t F E) (G E) := by
  rw [display_overlap E F (firstBell e t G),display_overlap E (firstBell e t F) G]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [display_firstBell,display_firstBell]
  split
  · exact (P_proj _).adjoint _ _
  · simp

theorem firstBell_weight (e : M.Event) (t : Fin n) (E : Ensemble M C) (F : Flow M C) :
    weight (firstBell e t F E) ≤ weight (F E) := by
  rw [display_weight E (firstBell e t F),display_weight E F]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [display_firstBell]
  split
  · exact (P_proj _).bound _
  · rw [weight_zero]; exact weight_nonneg _

theorem unit_firstBell (e : M.Event) (hr : i ≠ ref) (ht : i ≠ stored t)
    (q : Pair k) (F : Flow M C) :
    unit i q (firstBell e t F) = firstBell e t (unit i q F) := by
  simp only [firstBell_apply,map_smul,map_sum,unit_comm hr,unit_comm ht,unit_gate]

theorem centered_firstBell (e : M.Event) (t s : Fin n) (q : Pair k) (F : Flow M C) :
    centered (half s) q (firstBell e t F) = firstBell e t (centered (half s) q F) := by
  rw [centered_apply,centered_apply,map_sub,map_smul,unit_firstBell e
    (by simp [half,ref]) (by simp [half,stored])]

theorem firstBell_gate (e f : M.Event) (t s : Fin n) (F : Flow M C) :
    firstBell e t (gate f s F) = gate f s (firstBell e t F) := by
  simp only [firstBell_apply,map_smul,map_sum,unit_gate,gate_comm e f t s]

variable [NeZero k]

theorem firstBell_local (e : M.Event) (ht : t.val < m) :
    Local m (firstBell (C := C) e t) :=
  (Local.sum _ fun p _ => ((ref_local p).mul (first_local ht p)).mul
    (gate_local e ht)).smul _

theorem firstBell_watched {e : M.Event} {D : Fin n → Geometry k}
    {b : Base (Wire k) (Private k) n} {d : Bit} (he : Announces e t d)
    (h : Early D b t F) :
    firstBell e t F ∈ watched C D b t e d := by
  rw [firstBell_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ =>
    watch_ref (watch_first (watch h he) p) p)

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
