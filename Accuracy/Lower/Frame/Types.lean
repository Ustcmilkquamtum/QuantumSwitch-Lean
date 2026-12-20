import Accuracy.Lower.Mass
import QuantumSwitch.Circuits.Schedule
import QuantumSwitch.Haar.Derivative

/-!
# Registers for the output-frame lower bound

The six k-dimensional code sectors suffice by target restriction.
We store the metric on the three private registers (colour, X, Y).
The overlap array Z is extended by zeros on inactive rows. The second
summand of the physical private register records the reset of stage 2.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

abbrev Pair (k : ℕ) := Fin k × Fin k
abbrev Data (k : ℕ) := Bit × Fin k
abbrev Target (k : ℕ) := Fin 3 × Data k
abbrev Record (k : ℕ) := Bit × Pair k
abbrev Private (k : ℕ) := Record k ⊕ Record k
abbrev Basis (k : ℕ) := Haar.Frame (Data k)
abbrev Wire (k : ℕ) := Register.of (Target k)
abbrev Visible (k : ℕ) := Bit × Target k
abbrev Oracle (k : ℕ) := Private k → CMatrix (Target k)

/-- Real normalization written as a complex scalar. -/
def bell (k : ℕ) : ℂ := (Real.sqrt (k : ℝ) : ℂ)⁻¹

variable {k : ℕ}

@[simp] theorem conj_bell (k : ℕ) : conj (bell k) = bell k := by simp [bell]

theorem bell_sq (k : ℕ) : bell k * bell k = (k : ℂ)⁻¹ := by
  rw [bell, ← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
  simp

theorem bell_cancel (k : ℕ) [NeZero k] : (k : ℂ) * (bell k * bell k) = 1 := by
  rw [bell_sq, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne k)]

/-- L gives the actual private vectors. R is the inverse used only
in tests. The off-diagonal metric block is the reshuffling of Z. -/
structure Geometry (k : ℕ) where
  Z : CMatrix (Pair k)
  L : CMatrix (Record k)
  R : CMatrix (Record k)
  inv : R * L = 1
  diagonal : ∀ (c : Bit) (r s : Pair k),
    (Lᴴ * L) (c,r) (c,s) = if r = s then 1 else 0
  off : ∀ (x y i j : Fin k), (Lᴴ * L) (0,x,i) (1,y,j) = Z (x,y) (i,j)
  bound : ‖R‖ ≤ 2

/-- A unitary frame column as a function of its visible row. -/
def column (V : Basis k) (c : Bit) (j : Fin k) : Data k → ℂ := fun y => V.val y (c,j)

theorem column_pair (V : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (column V c i) (column V d j) = if (c,i) = (d,j) then 1 else 0 := by
  have h : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  simpa [Matrix.mul_apply, Matrix.one_apply, overlap, column] using
    congrArg (fun A => A (c,i) (d,j)) h

namespace Geometry

def recVec (G : Geometry k) (c : Bit) (x i : Fin k) : Record k → ℂ :=
  fun e => G.L e (c,x,i)

theorem rec_same (G : Geometry k) (c : Bit) (x y i j : Fin k) :
    overlap (G.recVec c x i) (G.recVec c y j) = if (x,i) = (y,j) then 1 else 0 := by
  simpa [Matrix.mul_apply, overlap, recVec] using G.diagonal c (x,i) (y,j)

theorem rec_cross (G : Geometry k) (x y i j : Fin k) :
    overlap (G.recVec 0 x i) (G.recVec 1 y j) = G.Z (x,y) (i,j) := by
  simpa [Matrix.mul_apply, overlap, recVec] using G.off x y i j

theorem rec_recover (G : Geometry k) (c : Bit) (x i : Fin k) (e : Record k) :
    (G.R *ᵥ G.recVec c x i) e = if e = (c,x,i) then 1 else 0 := by
  simpa [Matrix.mulVec, dotProduct, recVec, Matrix.one_apply, Matrix.mul_apply] using
    congrArg (fun A => A e (c,x,i)) G.inv

/-- The 0 ← 1 block in raw private coordinates. -/
def shift (D : CMatrix (Pair k)) : CMatrix (Record k) :=
  Matrix.of fun u v => if u.1 = 0 ∧ v.1 = 1 then D u.2 v.2 else 0

/-- The transfer on actual private coordinates. -/
def transfer (G : Geometry k) (D : CMatrix (Pair k)) : CMatrix (Record k) :=
  G.Rᴴ * shift D * G.R

theorem transfer_cancel (G : Geometry k) (D : CMatrix (Pair k)) :
    G.Lᴴ * G.transfer D * G.L = shift D := by
  rw [transfer, Matrix.mul_assoc, Matrix.mul_assoc, G.inv, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, G.inv, Matrix.conjTranspose_one,
    Matrix.one_mul]

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
