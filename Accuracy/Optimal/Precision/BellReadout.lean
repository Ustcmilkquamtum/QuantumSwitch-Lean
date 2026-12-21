import Accuracy.Optimal.Precision.MomentsBell

/-! # A direction bound uniform over additional indices and all public frames -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

theorem bill_mass (J : Readout k (S.Rest C a)) (b : Bit) (T : Finset (Fin q))
    (h : ∑ t ∈ T, Blank.test (S.showB C a) b t ≤ ((k:ℝ)^2 + T.card) • J.rays)
    (v : Fin k → Film k K (S.Evidence C a)) :
    (∑ t ∈ T, ∑ y, ∑ z, ((v y).duet (Film.act (S.Bline C a b t y z) (v z))).re) ≤
      ((k:ℝ)^2+T.card) * S.directed C a J v := by
  let U (t : Fin q) (y z : Fin k) := Film.act (S.Bline C a b t y z) (v z)
  let W (z : J.labels) := Film.act (S.observe C a J z) (∑ y, conj (J.dir z y) • v y)
  have hi (t : Fin q) (y z : Fin k) := ((v y).integrable_pair (U t y z)).re
  have hh := integral_mono
    (integrable_finsetSum T fun t _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun z _ => hi t y z)
    ((integrable_finsetSum _ fun z _ => (W z).integrable_weight).const_mul
      ((k:ℝ)^2+T.card))
    (S.bill_le C a J b T h v)
  rw [integral_const_mul,integral_finsetSum _ (fun z _ => (W z).integrable_weight),
    integral_finsetSum T (fun t _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun z _ => hi t y z)] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun z _ => hi t y z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun z _ => hi t y z)]
  exact Finset.sum_congr rfl fun z _ => (integral_re ((v y).integrable_pair (U t y z))).symm

theorem direction_bound (b : Bit) (T : Finset (Fin q)) :
    S.DirectionBound C a b T := by
  obtain ⟨J,hJ⟩ := Blank.measure (S.showB C a) b T
  refine ⟨J,?_⟩
  intro I _ v
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => S.bill_mass C a J b T hJ (v i)

theorem directed_bell (b : Bit) (T : Finset (Fin q)) {I : Type} [Fintype I]
    (v : I → Fin k → Film k K (S.Evidence C a)) :
    ∃ J : Readout k (S.Rest C a),
    (∑ t ∈ T, ∑ i, ∑ y, ∑ z,
      ((v i y).duet (Film.act (S.Bline C a b t y z) (v i z))).re) ≤
        ((k:ℝ)^2+T.card) * ∑ i, S.directed C a J (v i) := by
  obtain ⟨J,hJ⟩ := S.direction_bound C a b T
  exact ⟨J,hJ v⟩

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
