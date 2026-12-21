import Accuracy.Optimal.Moderate.Boundary
import Accuracy.Optimal.Moderate.Dense

/-! # Both marked forms are matrix coefficients of the same product -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} {G : Type} {t s : Fin n} {C : Protocol k n}
  {D : Fin n → Geometry k} {X Y : Finset (Fin n)}

def encoded (D : Fin n → Geometry k) (b : Bit) (u : State C) : Dense k n (Reserve C) :=
  fun z => endpoint D b u z.1 z.2

theorem panel_encoded (D : Fin n → Geometry k) (b : Bit) (u : State C) (i : Pair k) :
    panel i (encoded D b u) = endpoint D b u i := rfl

def window (U : Pair k → ℂ) : CMatrix (Pair k) :=
  Matrix.of fun r l => U l * conj (U r)

def travel (X Y : Finset (Fin n)) (w : List Bool) (M : CMatrix (Pair k)) :
    Module.End ℂ (Dense k n G) :=
  push (plusB.inked X Y) * spread M * push (printedPath k X Y w)

variable [NeZero k]

def endState (C : Protocol k n) (p : ℝ) (A B : Location k n) (b : Bit) :=
  encoded (layout A B) b (stripped C p A B b 0)

theorem travel_pair (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (w : List Bool) (M : CMatrix (Pair k)) :
    overlap (endState C p A B 0) (travel X Y w M (endState C p A B 1)) =
      ∑ m, ∑ l, ∑ u, ∑ r, M r l * term X Y w (readings C p A B) m l u r := by
  rw [travel,Module.End.mul_apply,Module.End.mul_apply,sandwich]
  simp only [endState,panel_encoded,term_edge]

theorem travel_open (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (w : List Bool) (U : Pair k → ℂ) :
    openForm X Y w U (readings C p A B) =
    openScale k w * overlap (endState C p A B 0)
      (travel X Y w (window U) (endState C p A B 1)) := by
  rw [travel_pair]
  rfl

theorem travel_close (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (w : List Bool) :
    closeForm X Y w (readings C p A B) =
    closeScale k w * overlap (endState C p A B 0)
      (travel X Y w 1 (endState C p A B 1)) := by
  rw [travel_pair]
  simp [closeForm,Matrix.one_apply,ite_mul]


end QuantumSwitch.Accuracy.Optimal.Moderate
