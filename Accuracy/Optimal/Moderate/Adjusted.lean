import Accuracy.Optimal.Moderate.CrossAt
import Accuracy.Optimal.Moderate.HaarSum

/-! # Contraction of two traceless matrix-unit indices -/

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

def bond (i j : Site n) (F : Flow M C) : Flow M C :=
  (k : ℂ)⁻¹ • ∑ l, centered i l (unit j l F)

omit [NeZero k] in
theorem bond_eq (i j : Site n) (F : Flow M C) :
    bond i j F = ((k : ℂ)⁻¹ • ∑ l, unit i l (unit j l F)) - (debit k : ℂ) • F := by
  have he : ∑ l, trUnit l • unit j l F = (k : ℂ)⁻¹ • F := by
    simp only [trUnit,Fintype.sum_prod_type,ite_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,← Finset.smul_sum,unit_sum]
  simp only [bond,centered_apply,Finset.sum_sub_distrib,he,smul_sub,smul_smul,
    debit,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,sq]

omit [NeZero k] in
theorem display_bond (E : Ensemble M C) (z : E.Index) (i j : Site n) (F : Flow M C) :
    displayAt E z (bond i j F) = adjusted i j (displayAt E z F) := by
  simp only [bond_eq,map_sub,map_smul,map_sum,display_unit,adjusted,
    Fintype.sum_prod_type,link_eq,Fintype.card_fin]

omit [NeZero k] in
theorem bond_zero (i j : Site n) : bond i j (0 : Flow M C) = 0 := by
  simp [bond]

end Flow

namespace Trial

variable [NeZero k] (T : Trial M)

open Flow

def strand (t s : Fin n) (l q : Pair k) (F : Flow M C) :=
  unit target q (centered (half t) l (T.head t (T.edge s l q F)))

theorem strand_eq (t s : Fin n) (l q : Pair k) (F : Flow M C) :
    T.strand t s l q F = T.head t (centered (half t) l
      (unit (stored s) l (centered (half s) q (unit target q (gate (T.event 1) s F))))) := by
  rw [strand,centered_firstBell,unit_firstBell _
    (by simp [target,ref]) (by simp [target,stored]),← centered_unit (by simp [half,target]),
    mark_swap,unit_comm (show target ≠ stored s by simp [target,stored]),
    ← centered_unit (by simp [half,target])]

def segment (t s : Fin n) (F : Flow M C) : Flow M C :=
  T.head t (bond (half t) (stored s) (bond (half s) target (gate (T.event 1) s F)))

theorem segment_eq (t s : Fin n) (F : Flow M C) :
    T.segment t s F = (debit k : ℂ) • ∑ l, ∑ q, T.strand t s l q F := by
  simp only [segment,bond,map_sum,map_smul,← Finset.smul_sum,smul_smul,T.strand_eq,
    debit,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,sq]

theorem segment_view (t s : Fin n) (F : Flow M C) (E : Ensemble M C) (i : E.Index) :
    displayAt E i (T.segment t s F) =
      if t ∈ E.selected (T.event 0) i ∧ s ∈ E.selected (T.event 1) i then
        centeredTest t s (displayAt E i F) else 0 := by
  rw [segment,display_firstBell,display_bond,display_bond,display_gate]
  split_ifs <;> first | rfl | tauto | simp [adjusted]

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
