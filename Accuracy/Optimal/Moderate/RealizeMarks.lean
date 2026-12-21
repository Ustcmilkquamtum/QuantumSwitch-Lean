import Accuracy.Optimal.Moderate.Printing
import Accuracy.Optimal.Moderate.ChainMarks

/-!
# Intertwining the formal derivative algebra with physical marks

The tester can be any linear functional on the private history. This
allows an arbitrary prefix of the product to be folded into the tester.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} {G : Type} {t s : Fin n} {C : Protocol k n}
  {D : Fin n → Geometry k} {X Y : Finset (Fin n)}

abbrev PrintOp (k n : ℕ) (G : Type) := Module.End ℂ (Print k n G)
abbrev PrintBlock (k n : ℕ) (G : Type) := Matrix (Pair k) (Pair k) (PrintOp k n G)

structure Realizes (P : RecordOp k n) (T : PrintOp k n G) : Prop where
  commute : ∀ t e, Commute P (stamp t e)
  act : ∀ (D : Fin n → Geometry k) (f : Print k n G →ₗ[ℂ] ℂ)
    (v : Sheet n (Private k) G) (z : Tape k n),
    P (fun y => f (printMap D y v)) z = f (T (printMap D z v))

variable {P : RecordOp k n} {T : PrintOp k n G}

theorem Realizes.sum {I : Type} (s : Finset I) {M : I → RecordOp k n}
    {N : I → PrintOp k n G} (h : ∀ i ∈ s, Realizes (M i) (N i)) :
    Realizes (∑ i ∈ s, M i) (∑ i ∈ s, N i) where
  commute t e := by
    show _ * _ = _ * _
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => (h i hi).commute t e
  act D f v z := by
    rw [LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).act D f v z

theorem Realizes.prepend (h : Realizes P T) (t : Fin n) (e : Stamp k) :
    Realizes (stamp t e * P) (writeSite t (overwriteMark e) * T) where
  commute s a := (stamp_comm t s e a).mul_left (h.commute s a)
  act D f v z := by
    rw [← (h.commute t e).eq,Module.End.mul_apply]
    have hs : stamp t e (fun y => f (printMap D y v)) =
        fun y => (f.comp (writeSite t (overwriteMark e))) (printMap D y v) := by
      funext y
      rw [stamp_apply,LinearMap.comp_apply,write_print]
      split <;> simp
    rw [hs,h.act]
    rfl

theorem realizes_one : Realizes (1 : RecordOp k n) (1 : PrintOp k n G) where
  commute _ _ := Commute.one_left _
  act _ _ _ _ := rfl

def Letter.inked (d : Letter) (X Y : Finset (Fin n)) : PrintBlock k n G :=
  Matrix.of fun r j => ∑ t ∈ d.slots X Y, writeSite t (overwriteMark (d.entry r j))

theorem Realizes.letter (h : Realizes P T) (d : Letter) (r j : Pair k) :
    Realizes (d.block X Y r j * P) (d.inked X Y r j * T) := by
  rw [Letter.block,Letter.inked,Matrix.of_apply,Matrix.of_apply,Finset.sum_mul,Finset.sum_mul]
  exact Realizes.sum _ (fun t _ => h.prepend t (d.entry r j))

def Represents (M : BlockOp k n) (N : PrintBlock k n G) := ∀ i j, Realizes (M i j) (N i j)

theorem Represents.left {M : BlockOp k n} {N : PrintBlock k n G} (h : Represents M N)
    (d : Letter) : Represents (d.block X Y * M) (d.inked X Y * N) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Realizes.sum _ (fun r _ => (h r j).letter d i r)

theorem represents_letter (d : Letter) :
    Represents (d.block X Y) (d.inked X Y : PrintBlock k n G) := by
  intro i j
  simpa only [mul_one] using (realizes_one (G := G)).letter (X := X) (Y := Y) d i j

def printedPath (k : ℕ) (X Y : Finset (Fin n)) : List Bool → PrintBlock k n G
  | [] => plusA.inked X Y
  | b::w => (growLeft b).inked X Y * ((growRight b).inked X Y * printedPath k X Y w)

theorem represents_path (w : List Bool) :
    Represents (markPath k X Y w) (printedPath (G := G) k X Y w) := by
  induction w with
  | nil => exact represents_letter plusA
  | cons b w ih => exact (ih.left (growRight b)).left (growLeft b)


end QuantumSwitch.Accuracy.Optimal.Moderate
