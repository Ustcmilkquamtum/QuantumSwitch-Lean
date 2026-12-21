import Accuracy.Optimal.Moderate.ReleaseRates

/-! # Differentiating a coefficient after any number of previous marks -/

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

def hit (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n)) (α : ℝ)
    (m u : Pair k) (P : RecordOp k n) (x : Draw k) :=
  P (samples D c Y α x m u) (emptyTape k n)

theorem hit_smooth (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n)) (α : ℝ)
    (m u : Pair k) (P : RecordOp k n) :
    ContDiff ℝ 1 (hit D c Y α m u P) := marked_smooth _ _ _ _ _ _ _ _

theorem hit_diff (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n)) (α : ℝ)
    (m u : Pair k) (P : RecordOp k n) (x : Draw k) :
    DifferentiableAt ℝ (hit D c Y α m u P) x :=
  (hit_smooth _ _ _ _ _ _ _).differentiable one_ne_zero x

theorem commutes_one : Commutes (1 : RecordOp k n) := fun _ _ => Commute.one_left _

theorem Commutes.mul (hP : Commutes P) (hQ : Commutes Q) : Commutes (P*Q) :=
  fun t e => (hP t e).mul_left (hQ t e)

theorem commutes_letter (d : Letter) (X Y : Finset (Fin n)) (r j : Pair k) :
    Commutes (d.block X Y r j) := d.block_comm X Y r j

theorem commutes_path (X Y : Finset (Fin n)) (w : List Bool) (r j : Pair k) :
    Commutes (markPath k X Y w r j) :=
  (represents_path (G := Unit) w r j).commute

theorem Commutes.letter_left (hP : Commutes P) (d : Letter) (r j : Pair k) :
    Commutes (d.block X Y r j * P) := (commutes_letter _ _ _ _ _).mul hP

variable [NeZero k]

theorem hitV (hd : Disjoint X Y) (hf : X ∪ Y = Finset.univ)
    (hP : Commutes P) (i : Pair k) (x : Draw k) :
    δ (hit D c Y α m u P) x (1,i) =
      ∑ l, ((α:ℂ) * coord x 0 l) * hit D c Y α m u (plusA.block X Y l i * P) x := by
  have h := (variesV hd hf α x i).marked D c m u hP (emptyTape k n)
  rw [replace_apply] at h
  refine h.trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hit,Module.End.mul_apply,Letter.block,Matrix.of_apply,LinearMap.sum_apply,Finset.sum_apply]
  rfl

theorem hitW (X : Finset (Fin n))
    (hP : Commutes P) (i : Pair k) (x : Draw k) :
    δ (hit D c Y α m u P) x (2,i) =
      ∑ l, ((α:ℂ) * conj (coord x 0 l)) * hit D c Y α m u (plusB.block X Y i l * P) x := by
  have h := (variesW Y α x i).marked D c m u hP (emptyTape k n)
  rw [replace_apply] at h
  refine h.trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hit,Module.End.mul_apply,Letter.block,Matrix.of_apply,LinearMap.sum_apply,Finset.sum_apply]
  rfl

theorem hitWbar (X : Finset (Fin n))
    (hP : Commutes P) (i : Pair k) (x : Draw k) :
    δbar (hit D c Y α m u P) x (2,i) =
      ∑ l, ((α:ℂ) * coord x 0 l) * hit D c Y α m u (minusB.block X Y l i * P) x := by
  have h := (variesWbar Y α x i).marked D c m u hP (emptyTape k n)
  rw [replace_apply] at h
  refine h.trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hit,Module.End.mul_apply,Letter.block,Matrix.of_apply,LinearMap.sum_apply,Finset.sum_apply]
  rfl

theorem hitUbar (hd : Disjoint X Y) (hf : X ∪ Y = Finset.univ)
    (hP : Commutes P) (i : Pair k) (x : Draw k) :
    δbar (hit D c Y α m u P) x (0,i) =
      (∑ j, ((α:ℂ) * conj (coord x 1 j)) * hit D c Y α m u (minusA.block X Y j i * P) x) +
       ∑ j, ((α:ℂ) * coord x 2 j) * hit D c Y α m u (plusB.block X Y j i * P) x := by
  have h := (variesUbar hd hf α x i).marked D c m u hP (emptyTape k n)
  rw [replace_apply,Fintype.sum_sum_type] at h
  refine h.trans ?_
  apply congrArg₂ (· + ·) <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [hit,Module.End.mul_apply,Letter.block,Matrix.of_apply,LinearMap.sum_apply,Finset.sum_apply] <;> rfl


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
