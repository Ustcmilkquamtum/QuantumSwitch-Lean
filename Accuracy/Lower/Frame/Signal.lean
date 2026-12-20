import Accuracy.Lower.Frame.PairBound
import Accuracy.Lower.Frame.Units

/-!
# Matrix entries for marked queries

The signal at one occurrence is an unnormalized raw matrix unit on X
tensored with an arbitrary matrix on Y. The inverse metric is applied
on both sides. The first insertion returns the block label, the second
consumes it and supplies the normalization.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped Kronecker

variable {k n : ℕ} {T X Y : Register} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S] {C : Comb T X Y n}

omit [Fintype S] [DecidableEq R] [DecidableEq S] in
theorem touch_corners (s : Fin n) (M : Matrix (S × E) (R × E) ℂ)
    (v : Space C E R → ℂ) (a : S) (h : Fin n → E) (y : C.env × Y) :
    touch C s M v (a,h,y) =
      ∑ r, ∑ e, corner M a r (h s) e * v (r,update h s e,y) := by
  rw [touch_apply, Fintype.sum_prod_type]
  rfl

def unitEntry (l : Pair k) : CMatrix (Fin k) :=
  Matrix.of fun i j => if l = (i,j) then 1 else 0

def withUnit (R : Type) [DecidableEq R] (l : Pair k) : CMatrix (R × Fin k) :=
  (1 : CMatrix R) ⊗ₖ unitEntry l

def rawSignal (p : Pair k) (D : CMatrix (Fin k)) : CMatrix (Pair k) :=
  Matrix.of fun i j => if p = (i.1,j.1) then D i.2 j.2 else 0

theorem rawSignal_smul (p : Pair k) (z : ℂ) (D : CMatrix (Fin k)) :
    rawSignal p (z • D) = z • rawSignal p D := by
  ext i j
  simp [rawSignal, mul_ite]

@[simp] theorem rawSignal_zero (p : Pair k) : rawSignal p 0 = 0 := by ext; simp [rawSignal]

theorem rawSignal_adjoint (p : Pair k) (D : CMatrix (Fin k)) :
    (rawSignal p D)ᴴ = rawSignal p.swap Dᴴ := by
  ext i j
  simp [rawSignal, Prod.swap, Prod.ext_iff, and_comm, apply_ite (starRingEnd ℂ)]

theorem unit_adjoint (l : Pair k) : (unitEntry l)ᴴ = unitEntry l.swap := by
  ext i j
  simp [unitEntry, Prod.swap, Prod.ext_iff, and_comm]

theorem withUnit_corner (R : Type) [DecidableEq R] (l : Pair k) (a r : R) :
    corner (withUnit R l) a r = if a = r then unitEntry l else 0 := by
  ext i j
  by_cases ha : a = r <;> simp [corner, withUnit, ha]

namespace Geometry

def signal (G : Geometry k) (c d : Bit) (p : Pair k) (D : CMatrix (Fin k)) :
    CMatrix (Private k) := (G.decode c)ᴴ * (rawSignal p D * G.decode d)

@[simp] theorem signal_zero (G : Geometry k) (c d : Bit) (p : Pair k) :
    G.signal c d p 0 = 0 := by simp [signal]

theorem signal_smul (G : Geometry k) (c d : Bit) (p : Pair k) (z : ℂ)
    (D : CMatrix (Fin k)) :
    G.signal c d p (z • D) = z • G.signal c d p D := by
  rw [signal, rawSignal_smul, Matrix.smul_mul, Matrix.mul_smul, signal]

theorem signal_adjoint (G : Geometry k) (c d : Bit) (p : Pair k) (D : CMatrix (Fin k)) :
    (G.signal c d p D)ᴴ = G.signal d c p.swap Dᴴ := by
  simp only [signal, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    rawSignal_adjoint, Matrix.mul_assoc]

theorem opening_corner (G : Geometry k) (c d : Bit) (I : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (p : Pair k) (a : S) (r : R) :
    corner (G.opening c d I D) (p,a) r =
      if p ∈ I then G.signal c d p (corner D a r) else 0 := by
  rw [opening, directed_corner]
  have he : corner (openRaw I D) (p,a) r =
      if p ∈ I then rawSignal p (corner D a r) else 0 := by
    ext i j
    by_cases hp : p ∈ I <;> simp [corner, openRaw, hp, rawSignal, Prod.ext_iff]
  rw [he]
  split <;> simp [signal]

theorem closing_corner (G : Geometry k) (c d : Bit)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (p : Pair k) (a : S) (r : R) :
    corner (G.closing c d D) a (p,r) =
      (k : ℂ)⁻¹ • G.signal c d p (corner D a r) := by
  change corner (G.directed c d (closeRaw D)) a (p,r) = _
  rw [directed_corner]
  have he : corner (closeRaw D) a (p,r) =
      (k : ℂ)⁻¹ • rawSignal p (corner D a r) := by
    ext i j
    simp [corner, closeRaw, rawSignal, Prod.ext_iff, mul_ite, eq_comm]
  rw [he, Matrix.smul_mul, Matrix.mul_smul, signal]

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
