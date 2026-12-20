import Accuracy.Allocation.Types

/-! # The two experiments at a marked call -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History} {m : ℕ}

def bellScale (I : Type) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I) : ℂ)⁻¹

def opened (C : Layout I T) (Q : SlotsMap I T H) (c : Color) (j : H.J) :
    Opened I T (H.m j) :=
  Matrix.of fun p y =>
    bellScale I * (bellScale I * raw Q j
      (Matrix.single (C.F y.2) (C.E c p.1.2) 1) 0 (C.D c p.1.1) p.2 y.1)

def retained (C : Layout I T) (X : Opened I T m) : Retained I m :=
  Matrix.of fun p y => X p ((0,C.F y.2),y.1)

def inserted (C : Layout I T) (Q : SlotsMap I T H) (b : Fin 2) (c : Color) (j : H.J) :
    Inserted I T (H.m j) :=
  Matrix.of fun p y => bellScale I *
    raw Q j (Matrix.single (C.D c p.1) C.s 1) b C.s p.2 y

def flag (C : Layout I T) (c : Color) (X : Inserted I T m) : Flag I m :=
  Matrix.of fun p _ => X (p.1.1,p.2) (1,C.E c p.1.2)

def data (C : Layout I T) (c : Color) (X : Inserted I T m) : Data I m :=
  Matrix.of fun w _ => bellScale I * ∑ i, X (i,w) (0,C.D c i)

def rest (C : Layout I T) (X : Inserted I T m) : Rest I m :=
  Matrix.of fun p _ => X p (0,C.s)

def shared (G : Flag I m) : Retained I m :=
  Matrix.of fun p y => if y.1 = y.2 then bellScale I * G p () else 0

def dataTerm (C : Layout I T) (b : Fin 2) (c : Color) (A : Data I m) : Inserted I T m :=
  Matrix.of fun p y => if y = (b,C.D c p.1) then bellScale I * A p.2 () else 0

def restTerm (C : Layout I T) (b : Fin 2) (B : Rest I m) : Inserted I T m :=
  Matrix.of fun p y => if y = (b,C.s) then B p () else 0

def flagTerm (C : Layout I T) (c : Color) (G : Flag I m) : Inserted I T m :=
  Matrix.of fun p y => ∑ i, if y = (1,C.E c i) then G ((p.1,i),p.2) () else 0

def predicted (C : Layout I T) (p : ℝ) (b : Fin 2) (c : Color)
    (A : Data I m) (B : Rest I m) (G : Flag I m) : Inserted I T m :=
  if b = 0 then dataTerm C 0 c A + restTerm C 0 B else
    (Real.sqrt (1-p) : ℂ) • dataTerm C 1 c A + restTerm C 1 B + flagTerm C c G

def sector (C : Layout I T) (c : Color) (y : Fin 2 × T) : Prop :=
  y.1 = 0 ∧ ((∃ i, y.2 = C.D c i) ∨ (∃ i, y.2 = C.E c i) ∨ ∃ i, y.2 = C.F i)

instance (C : Layout I T) (c : Color) (y : Fin 2 × T) : Decidable (sector C c y) := by
  unfold sector
  infer_instance

def restricted (C : Layout I T) (c : Color) (X : Opened I T m) : Opened I T m :=
  Matrix.of fun p y => if sector C c y.1 then X p y else 0

def replacement (C : Layout I T) (Q : SlotsMap I T H) (b : Fin 2) (j : H.J) :
    Matrix (H.P I j) (Fin 2 × T) ℂ := raw Q j (Matrix.single C.s C.s 1) b C.s

def flipped {A : Type} (X : Matrix A (Fin 2 × T) ℂ) : Matrix A (Fin 2 × T) ℂ :=
  Matrix.of fun p y => X p (Equiv.swap (0 : Fin 2) 1 y.1,y.2)

def h (C : Layout I T) (Q : SlotsMap I T H) (c : Color) (j : H.J) :=
  retained C (opened C Q c j)

def g (C : Layout I T) (Q : SlotsMap I T H) (c : Color) (j : H.J) :=
  flag C c (inserted C Q 1 c j)

def a (C : Layout I T) (Q : SlotsMap I T H) (c : Color) (j : H.J) :=
  data C c (inserted C Q 0 c j)

def b (C : Layout I T) (Q : SlotsMap I T H) (c : Color) (j : H.J) :=
  rest C (inserted C Q 0 c j)

def response (C : Layout I T) (Q : SlotsMap I T H) : CMatrix (Pair I) :=
  ∑ j, partialTraceB (h C Q 1 j * (h C Q 0 j)ᴴ)

end QuantumSwitch.Accuracy.Allocation
