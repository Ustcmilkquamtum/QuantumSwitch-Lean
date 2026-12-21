import Accuracy.Optimal.Moderate.OpenIBP

/-! # The two-step expansions with all cutoff errors kept explicit -/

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

def outgoing (m u : Pair k) (P : RecordOp k n) (l r : Pair k) (b : Bool) :=
  ∑ i, ∑ z, E.mixed m u ((growLeft b).block X Y z i * ((growRight b).block X Y i l * P)) z r

theorem nextA (hP : Charge D P j) (m u l r i : Pair k) :
    Gap (E.firstA m u P l r i)
      (ratio k α * ∑ z, E.mixed m u (plusA.block X Y z i * (minusA.block X Y i l * P)) z r)
      (leak k n (j+1)) := by
  refine (E.insertV (hP.add (X := X) (Y := Y) minusA i l) m u i 0 r).right ?_
  refine congrArg (ratio k α * ·) (Finset.sum_congr rfl fun z _ => ?_)
  exact E.moment_flip m u _ _ _

theorem nextB (hP : Charge D P j) (m u l r i : Pair k) :
    Gap (E.firstB m u P l r i)
      (ratio k α * ∑ z, E.mixed m u (minusB.block X Y z i * (plusB.block X Y i l * P)) z r)
      (leak k n (j+1)) := by
  refine (E.insertWbar (hP.add (X := X) (Y := Y) plusB i l) m u i r).right ?_
  refine congrArg (ratio k α * ·) (Finset.sum_congr rfl fun z _ => ?_)
  exact E.moment_flip m u _ _ _

def stepLeak (k n j : ℕ) := leak k n j + 2*((k:ℝ)^2*leak k n (j+1))

theorem step_ibp (hP : Charge D P j) (m u l r : Pair k) :
    Gap (E.mixed m u P l r)
      (E.diagonal m u P l r + (ratio k α)^2 *
        (E.outgoing m u P l r true + E.outgoing m u P l r false))
      (stepLeak k n j) := by
  have h := ((Gap.pair (E.nextA hP m u l r)).add
    (Gap.pair (E.nextB hP m u l r))).contraction E.ratio_small
  rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,← mul_assoc,← sq,← two_mul] at h
  exact (E.open_ibp hP m u l r).trans (h.add_left _)

def entrance (m u : Pair k) :=
  E.moment m u 1 (linearEntry false 1 m) (linearEntry false 2 u)

theorem initial_ibp (m u : Pair k) :
    Gap (E.entrance m u)
      ((ratio k α)^2 * ∑ l, ∑ r,
        E.mixed m u (plusB.block X Y u r * plusA.block X Y l m) l r)
      (leak k n 0 + (k:ℝ)^2 * leak k n 1) := by
  have hv := E.insertV (charge_one D) m u m 2 u
  have hw := (Gap.pair fun l =>
    E.insertW ((charge_one D).add (X := X) (Y := Y) plusA l m) m u u l).contraction E.ratio_small
  have h := hv.trans hw
  simp only [mul_one] at h
  rw [← Finset.mul_sum,← mul_assoc,← sq] at h
  exact h


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
