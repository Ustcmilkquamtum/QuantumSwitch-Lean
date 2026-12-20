import Accuracy.Allocation.Signals

/-!
# Early and late transfers on the private registers

The first color parameter is the row of the inserted matrix unit.
For the response h₁ h₀ᴴ the score uses row 0 and column 1. Dimension
normalization is by the cardinality of the entire pair space.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {m r : ℕ}

abbrev dim (I : Type) [Fintype I] : ℝ := Fintype.card (Pair I)

def unit (c d : Color) (α β : Pair I) : CMatrix (Letter I) :=
  Matrix.single (c,α) (d,β) 1

def component (Z : CMatrix (Pair I)) (c d : Color) (i : Fin m) :
    CMatrix (Pair I × Words m (Letter I)) :=
  ∑ α : Pair I, ∑ β : Pair I,
    Matrix.single α β (Fintype.card (Pair I) : ℂ)⁻¹ ⊗ₖ
      site (1 : CMatrix (Letter I)) ((L Z)⁻¹ * unit c d α β * (L Z)⁻¹) i

def over (Z : CMatrix (Pair I)) (c d : Color) (s : Finset (Fin m)) :=
  ∑ i ∈ s, component Z c d i

def late (r u : ℕ) (Z : CMatrix (Pair I)) := over Z 0 1 (early r u)ᶜ

def fstWord {A : Type} (r u : ℕ) (w : Words (r+u) A) : Words r A :=
  fun i => w (Fin.castAdd u i)

def sndWord {A : Type} (r u : ℕ) (w : Words (r+u) A) : Words u A :=
  fun i => w (Fin.natAdd r i)

def extend {A : Type} (u : ℕ) (M : CMatrix (A × Words r (Letter I))) :
    CMatrix (A × Words (r+u) (Letter I)) :=
  Matrix.of fun p q => if sndWord r u p.2 = sndWord r u q.2 then
    M (p.1,fstWord r u p.2) (q.1,fstWord r u q.2) else 0

def averaged {A : Type} (M : CMatrix (I × A)) : CMatrix A :=
  ((Fintype.card I : ℂ)⁻¹) • partialTraceA M

def liftX {A : Type} (M : CMatrix (I × A)) : CMatrix (Pair I × A) :=
  Matrix.of fun p q => if p.1.2 = q.1.2 then M (p.1.1,p.2) (q.1.1,q.2) else 0

end QuantumSwitch.Accuracy.Allocation
