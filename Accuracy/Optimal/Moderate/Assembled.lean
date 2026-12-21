import Accuracy.Optimal.Moderate.Terminal
import Accuracy.Optimal.Moderate.WaveMass
import Accuracy.Optimal.Moderate.TailCost

/-!
# Physical states in the coordinates of the three Bell tests

All entries of the visible control and stage remain present. The two
distinguished wave indices are the reference and the last coordinate
of the output. No register is discarded in the change of coordinates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n} {A : Type} {M : Machine k n}

abbrev Rest (C : Protocol k n) (A : Type) :=
  A × (Fin n → Private k) × C.env × Bit × Fin 3 × Bit

def organize (C : Protocol k n) (A : Type) :
    (A × Space C (Private k) (Fin k)) ≃ (Pair k × Rest C A) where
  toFun p :=
    let (a,r,h,z,c,s,b,o) := p
    ((r,o),a,h,z,c,s,b)
  invFun p :=
    let ((r,o),a,h,z,c,s,b) := p
    (a,r,h,z,c,s,b,o)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Ensemble

variable (E : Ensemble M C)

abbrev Spare (i : E.Index) := Rest C (M.Memory (E.state i))
abbrev Output (i : E.Index) := Wave n (Fin k) (E.Spare i)

def assembled (i : E.Index) (v : State C) : E.Output i :=
  wave (organize C _) (E.vector i v)

theorem assembled_apply (i : E.Index) (v : State C)
    (x : Site n → Fin k) (a : M.Memory (E.state i)) (h : Fin n → Private k) (z : C.env)
    (c b : Bit) (s : Fin 3) :
    E.assembled i v (x,a,h,z,c,s,b) =
      E.vector i v (atPair x,a,x ref,h,z,c,s,b,x target) := rfl

theorem assembled_weight (i : E.Index) (v : State C) :
    weight (E.assembled i v) = weight (E.vector i v) := wave_weight _ _

theorem assembled_total (v : State C) : ∑ i, weight (E.assembled i v) = E.total v :=
  Finset.sum_congr rfl (fun i _ => E.assembled_weight i v)

variable [NeZero k] [DecidableEq (Space C (Private k) (Fin k))]

theorem assembled_y (d : Bit) (I : E.Index → Finset (Fin n)) (hi : ∀ i, I i ⊆ E.eligible d i)
    (r : ℕ) (v : State C) :
    ∑ i, yLoss (I i) r (E.assembled i v) ≤ E.moment d (some false) (r+1) v :=
  Finset.sum_le_sum fun i _ => wave_yLoss (organize C _) (hi i) r (E.vector i v)

theorem assembled_xy (d : Bit) (I : E.Index → Finset (Fin n)) (hi : ∀ i, I i ⊆ E.eligible d i)
    (r : ℕ) (v : State C) :
    ∑ i, xyLoss (I i) r (E.assembled i v) ≤ E.moment d (some true) (r+1) v :=
  Finset.sum_le_sum fun i _ => wave_xyLoss (organize C _) (hi i) r (E.vector i v)

omit [NeZero k] in
theorem assembled_count (d : Bit) (r : ℕ) (v : State C) :
    ∑ i : E.Index, (if r ≤ (E.eligible d i).card then weight (E.assembled i v) else 0) ≤
      E.moment d none r v := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [moments_count,assembled_weight]
  split
  · next h =>
    have hh : (1 : ℝ) ≤ ((E.eligible d i).card.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos h
    exact le_mul_of_one_le_left (weight_nonneg _) hh
  · exact mul_nonneg (by positivity) (weight_nonneg _)

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
