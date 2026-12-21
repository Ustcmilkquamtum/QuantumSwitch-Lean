import Accuracy.Optimal.Moderate.DoubleIBP

/-!
# Collecting all insertions of the next pair

The leftmost printed letter represents the terminal B mark throughout.
All scalar stamp operators commute, including stamps at identical slots.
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

def pathOp (X Y : Finset (Fin n)) (w : List Bool) (m l u r : Pair k) :=
  plusB.block X Y u r * markPath k X Y w l m

theorem charge_pathOp (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool)
    (m l u r : Pair k) :
    Charge D (pathOp X Y w m l u r) (2*w.length+2) :=
  (charge_path D X Y w l m).add plusB u r

omit [NeZero k] in
theorem reorder {P : RecordOp k n} (hP : Commutes P) (d : Letter) (u r : Pair k) :
    Commute P (d.block X Y u r) := by
  show _ * _ = _ * _
  rw [Letter.block,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => (hP t _).eq

omit [NeZero k] in
theorem pathOp_cons (X Y : Finset (Fin n)) (w : List Bool) (b : Bool)
    (m z u r : Pair k) :
    pathOp X Y (b::w) m z u r =
      ∑ i, ∑ l, (growLeft b).block X Y z i *
        ((growRight b).block X Y i l * pathOp X Y w m l u r) := by
  simp only [pathOp,markPath,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h := commutes_letter plusB X Y u r
  rw [(reorder (X := X) (Y := Y) h (growLeft b) z i).left_comm,
    (reorder (X := X) (Y := Y) h (growRight b) i l).left_comm]

theorem mixed_sum {I : Type} [Fintype I] (m u l r : Pair k) (P : I → RecordOp k n) :
    E.mixed m u (∑ i, P i) l r = ∑ i, E.mixed m u (P i) l r := by
  let f := linearEntry true 0 l
  let g := linearEntry false 0 r
  have he : (fun x => f x * (g x * E.sample m u (∑ i, P i) x)) =
      fun x => ∑ i, f x * (g x * E.sample m u (P i) x) := by
    funext x
    simp only [sample,hit,LinearMap.sum_apply,Finset.sum_apply,Finset.mul_sum]
  change E.law.mean (fun x => f x * (g x * E.sample m u (∑ i, P i) x)) = _
  rw [he,E.law.mean_sum _ (f := fun i x => f x * (g x * E.sample m u (P i) x))]
  · rfl
  · exact fun i _ => (linearEntry_smooth true 0 l).continuous.mul
      ((linearEntry_smooth false 0 r).continuous.mul (E.sample_smooth _ _ _).continuous)

theorem outgoing_fold (w : List Bool) (b : Bool) (m u r : Pair k) :
    (∑ l, E.outgoing m u (pathOp X Y w m l u r) l r b) =
      ∑ z, E.mixed m u (pathOp X Y (b::w) m z u r) z r := by
  simp only [outgoing,pathOp_cons,mixed_sum]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
