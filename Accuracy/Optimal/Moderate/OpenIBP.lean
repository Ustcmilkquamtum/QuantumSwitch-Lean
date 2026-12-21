import Accuracy.Optimal.Moderate.InsertIBP

/-!
# Differentiation at the open middle indices

The derivative of the conjugate middle coordinate closes the diagram.
Its other two contributions have the two possible orientations of a
new pair.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

variable [NeZero k]
namespace Experiment

variable (E : Experiment D X Y p ε α) {j : ℕ} {l r : Pair k}

def mixed (m u : Pair k) (P : RecordOp k n) (l r : Pair k) :=
  E.moment m u P (linearEntry true 0 l) (linearEntry false 0 r)

def diagonal (m u : Pair k) (P : RecordOp k n) (l r : Pair k) :=
  (k:ℂ)⁻¹ * (if r = l then 1 else 0) * E.law.mean (E.sample m u P)

def firstA (m u : Pair k) (P : RecordOp k n) (l r i : Pair k) :=
  E.moment m u (minusA.block X Y i l * P)
    (linearEntry false 1 i) (linearEntry false 0 r)

def firstB (m u : Pair k) (P : RecordOp k n) (l r i : Pair k) :=
  E.moment m u (plusB.block X Y i l * P)
    (linearEntry true 2 i) (linearEntry false 0 r)

theorem open_ibp (hP : Charge D P j) (m u l r : Pair k) :
    Gap (E.mixed m u P l r) (E.diagonal m u P l r + ratio k α *
      ((∑ i, E.firstA m u P l r i) + ∑ i, E.firstB m u P l r i)) (leak k n j) := by
  let U : Pair k ⊕ Pair k → Draw k → ℂ :=
    Sum.elim (linearEntry false 1) (linearEntry true 2)
  let H : Pair k ⊕ Pair k → Draw k → ℂ :=
    Sum.elim (fun i => E.sample m u (minusA.block X Y i l * P))
      (fun i => E.sample m u (plusB.block X Y i l * P))
  have hu (i) : Continuous (U i) := by
    cases i with
    | inl i => exact (linearEntry_smooth false 1 i).continuous
    | inr i => exact (linearEntry_smooth true 2 i).continuous
  have hh (i) : Continuous (H i) := by
    cases i with
    | inl i => exact (E.sample_smooth m u (minusA.block X Y i l * P)).continuous
    | inr i => exact (E.sample_smooth m u (plusB.block X Y i l * P)).continuous
  refine Gap.right (paired_ibp E.law true 0 l (linearEntry_smooth false 0 r)
    (E.sample_smooth m u P) (c := if r = l then 1 else 0) ?_
    (α := α) (U := U) (H := H) hu hh ?_ (E.product_bound hP m u false 0 r)) ?_
  · intro x
    change δbar (fun y => conj (coord y 0 r)) x (0,l) = _
    simp
  · intro x
    rw [Fintype.sum_sum_type]
    exact hitUbar E.tests.disjoint E.tests.all hP.commutes l x
  · rw [Fintype.sum_sum_type]
    apply congrArg (E.diagonal m u P l r + ·)
    apply congrArg (ratio k α * ·)
    apply congrArg₂ (· + ·) <;> refine Finset.sum_congr rfl fun i _ => ?_
    · exact pairing_flip E.law (linearEntry false 0 r) (linearEntry false 1 i) _
    · exact pairing_flip E.law (linearEntry false 0 r) (linearEntry true 2 i) _


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
