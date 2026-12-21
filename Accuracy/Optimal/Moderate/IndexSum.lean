import Accuracy.Optimal.Moderate.PathFold

/-! # Internal index contractions in the open and closed terms -/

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

def openSum (w : List Bool) (m u : Pair k) :=
  ∑ r, ∑ l, E.mixed m u (pathOp X Y w m l u r) l r

def closeSum (w : List Bool) (m u : Pair k) :=
  ∑ l, E.law.mean (E.sample m u (pathOp X Y w m l u l))

theorem diagonal_sum (w : List Bool) (m u r : Pair k) :
    (∑ l, E.diagonal m u (pathOp X Y w m l u r) l r) =
      (k:ℂ)⁻¹ * E.law.mean (E.sample m u (pathOp X Y w m r u r)) := by
  simp [diagonal,mul_ite,ite_mul]

theorem step_sum (w : List Bool) (m u : Pair k) :
    Gap (E.openSum w m u)
      ((k:ℂ)⁻¹ * E.closeSum w m u + (ratio k α)^2 *
        (E.openSum (true::w) m u + E.openSum (false::w) m u))
      ((k:ℝ)^2 * ((k:ℝ)^2 * stepLeak k n (2*w.length+2))) := by
  have h := Gap.pair fun r => Gap.pair fun l =>
    E.step_ibp (charge_pathOp D X Y w m l u r) m u l r
  refine h.right ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,diagonal_sum,outgoing_fold]
  rfl

theorem entrance_sum (m u : Pair k) :
    Gap (E.entrance m u) ((ratio k α)^2 * E.openSum [] m u)
      (leak k n 0 + (k:ℝ)^2 * leak k n 1) := by
  refine (E.initial_ibp m u).right ?_
  apply congrArg ((ratio k α)^2 * ·)
  exact Finset.sum_comm

def visibleValue := ∑ m, ∑ u, E.entrance m u

def openValue (w : List Bool) := openScale k w * ∑ m, ∑ u, E.openSum w m u

def closeValue (w : List Bool) := closeScale k w * ∑ m, ∑ u, E.closeSum w m u

theorem initial_gap :
    Gap E.visibleValue ((α:ℂ)^2 * E.openValue [])
      ((k:ℝ)^4 * (leak k n 0 + (k:ℝ)^2 * leak k n 1)) := by
  have h := Gap.pair fun m => Gap.pair (E.entrance_sum m)
  rw [← mul_assoc,← pow_add] at h
  refine h.right ?_
  simp only [openValue,openScale,List.length_nil,mul_zero,zero_add,← Finset.mul_sum,
    ratio,mul_pow]
  ring


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
