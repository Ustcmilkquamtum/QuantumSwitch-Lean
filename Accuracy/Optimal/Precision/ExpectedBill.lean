import Accuracy.Optimal.Precision.AveragedCost
import Accuracy.Optimal.Precision.LocalPrices

/-! # Integrating the positive test of a tuple of films -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open MeasureTheory

namespace CostsAtMost

variable {X : Type} [Fintype X] [NeZero k] {n : ℕ} {I : Type} [Fintype I]

theorem value (A : CMatrix X) (u v : Film k K X) :
    CostsAtMost (fun w => (overlap (u w) (A *ᵥ v w)).re)
      (u.duet (Film.act A v)).re := by
  have hi := u.integrable_pair (Film.act A v)
  refine of_integral hi.re ?_
  exact le_of_eq (integral_re hi)

theorem line (L : Fin k → Fin k → CMatrix X) (v : Fin k → Film k K X) :
    CostsAtMost (fun w => testLine L (fun y => v y w))
      (∑ y, ∑ z, ((v y).duet (Film.act (L y z) (v z))).re) :=
  sum Finset.univ fun y _ => sum Finset.univ fun z _ => value (L y z) (v y) (v z)

theorem list (T : Finset (Fin n)) (L : Fin n → Fin k → Fin k → CMatrix X)
    (v : I → Fin k → Film k K X) :
    CostsAtMost (fun w => ∑ t ∈ T, ∑ i, testLine (L t) (fun y => v i y w))
      (∑ t ∈ T, ∑ i, ∑ y, ∑ z, ((v i y).duet (Film.act (L t y z) (v i z))).re) :=
  sum T fun t _ => sum Finset.univ fun i _ => line (L t) (v i)

theorem pair (T : Finset (Fin n)) (L : Fin n → Fin k → Fin k → CMatrix X)
    (v : Pair k → Film k K X) :
    CostsAtMost (fun w => ∑ t ∈ T, testPair (L t) (fun l => v l w))
      (∑ t ∈ T, ∑ x, ∑ y, ∑ z, ((v (x,y)).duet (Film.act (L t y z) (v (x,z)))).re) :=
  list T L (fun x y => v (x,y))

theorem array (T : Finset (Fin n)) (L : Fin n → Fin k → Fin k → CMatrix X)
    (v : Pair k → I → Film k K X) :
    CostsAtMost (fun w => ∑ t ∈ T, ∑ i, testPair (L t) (fun l => v l i w))
      (∑ t ∈ T, ∑ x, ∑ i, ∑ y, ∑ z,
        ((v (x,y) i).duet (Film.act (L t y z) (v (x,z) i))).re) := by
  have he := list T L (fun (p : Fin k × I) y => v (p.1,y) p.2)
  simp only [Fintype.sum_prod_type] at he
  refine he.reduce ?_
  intro w
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end CostsAtMost

end QuantumSwitch.Accuracy.Optimal.Precision
