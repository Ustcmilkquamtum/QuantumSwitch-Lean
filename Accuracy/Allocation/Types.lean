import Accuracy.Score.Energy
import Accuracy.Score.Powers
import QuantumSwitch.QueryComplexity.Switch

/-!
# Shared spaces for the allocation argument

Letters carry a color, a data index and a flag index. A history j fixes
a classically selected slot, all auxiliary Kraus indices, and the pattern
of erasures. The letters within that pattern are always kept coherent.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

abbrev Color := Fin 2
abbrev Pair (I : Type) := I × I
abbrev Letter (I : Type) := Color × Pair I
abbrev Cells (I : Type) := (Color × I) ⊕ (Color × I) ⊕ I ⊕ Unit

structure Layout (I : Type) (T : Register) where
  coord : Cells I ↪ T

variable {I : Type} {T : Register}

def Layout.D (C : Layout I T) (c : Color) (i : I) := C.coord (.inl (c,i))
def Layout.E (C : Layout I T) (c : Color) (i : I) := C.coord (.inr (.inl (c,i)))
def Layout.F (C : Layout I T) (i : I) := C.coord (.inr (.inr (.inl i)))
def Layout.s (C : Layout I T) := C.coord (.inr (.inr (.inr ())))

def Γ [DecidableEq I] (Z : CMatrix (Pair I)) : CMatrix (Letter I) :=
  Matrix.of fun a b =>
    if a.1 = b.1 then (if a.2 = b.2 then 1 else 0)
    else if a.1 = 0 then Z a.2 b.2 else star (Z b.2 a.2)

def L [Fintype I] [DecidableEq I] (Z : CMatrix (Pair I)) := CFC.sqrt (Γ Z)

structure History where
  J : Register
  r : J → ℕ
  u : J → ℕ

abbrev History.m (H : History) (j : H.J) := H.r j + H.u j

def early (r u : ℕ) : Finset (Fin (r+u)) := Finset.univ.map (Fin.castAddEmb u)

def History.early (H : History) (j : H.J) := Allocation.early (H.r j) (H.u j)

abbrev History.P (H : History) (I : Type) (j : H.J) := Words (H.m j) (Letter I)

abbrev SlotsMap (I : Type) (T : Register) (H : History) :=
  ∀ j : H.J, H.P I j → CMatrix T →ₗ[ℂ] CMatrix T.controlled

variable {H : History}

def raw (Q : SlotsMap I T H) (j : H.J) (K : CMatrix T) (b : Fin 2) (x : T) :
    Matrix (H.P I j) T.controlled ℂ := Matrix.of fun w y => Q j w K y (b,x)

abbrev Opened (I : Type) (T : Register) (m : ℕ) :=
  Matrix (Pair I × Words m (Letter I)) ((Fin 2 × T) × I) ℂ

abbrev Retained (I : Type) (m : ℕ) :=
  Matrix (Pair I × Words m (Letter I)) (Pair I) ℂ

abbrev Inserted (I : Type) (T : Register) (m : ℕ) :=
  Matrix (I × Words m (Letter I)) (Fin 2 × T) ℂ

abbrev Flag (I : Type) (m : ℕ) :=
  Matrix (Pair I × Words m (Letter I)) Unit ℂ

abbrev Data (I : Type) (m : ℕ) := Matrix (Words m (Letter I)) Unit ℂ
abbrev Rest (I : Type) (m : ℕ) := Matrix (I × Words m (Letter I)) Unit ℂ

end QuantumSwitch.Accuracy.Allocation
