import Accuracy.Optimal.Shared.BPrice.Forms

/-! # Positivity of the projected partial trace -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 130000

variable {k K q R : ℕ}

variable {X : Type} [Fintype X] {L : Fin k → Fin k → CMatrix X}

def traceLine (Q : CMatrix (Fin k)) (L : Fin k → Fin k → CMatrix X)
    (i j : Fin k) := Q j i • ∑ x, L x x

theorem traceLine_nonneg {Q : CMatrix (Fin k)} (hQ : IsStarProjection Q)
    (h : nonneg L) : nonneg (traceLine Q L) := by
  intro v
  have he (i j : Fin k) : traceLine Q L i j = ∑ y, Q j i • L y y := by
    rw [traceLine,Finset.smul_sum]
  have hp (y : Fin k) : 0 ≤ testLine (fun i j => Q j i • L y y) v := by
    let f (p : Pair k) := if y = p.1 then v p.2 else 0
    have hh := product_nonneg Q L f hQ h
    unfold grid at hh
    rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)] at hh
    · apply hh.trans_eq
      unfold testLine
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
      · simp only [f,ite_true,product]
      · intro z _ hz
        simp [f,Ne.symm hz]
    · intro z _ hz
      simp [f,Ne.symm hz]
  rw [show traceLine Q L = (fun i j => ∑ y, Q j i • L y y) from funext fun i => funext (he i)]
  rw [testLine_sum Finset.univ (fun y i j => Q j i • L y y)]
  exact Finset.sum_nonneg fun y _ => hp y


end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
