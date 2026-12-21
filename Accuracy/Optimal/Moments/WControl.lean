import Accuracy.Optimal.Moments.WordControl
import Accuracy.Optimal.Moments.PairColumn

/-! # Stability of the mixed bound under the two operations of the moment recursion -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b t : ℝ}

variable {C : Couple k H} {c e : Bit} {l : ℕ} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

variable {v : X × H → ℂ} {W : ℝ}

namespace WordControl

theorem norm (h : WordControl C hl c e m W v) : mag v ≤ W := by
  simpa using h (j := 0) (by omega) (Product.id X)

theorem nonnegative (h : WordControl C hl c e m W v) : 0 ≤ W := (mag_nn _).trans h.norm

theorem shorten (h : WordControl C hl c e m W v) (hn : n ≤ m) :
    WordControl C hl c e n W v := fun h₀ hT => h (h₀.trans hn) hT

theorem go (h : WordControl C hl c e (m+1) W v) :
    WordControl C hl c e m (sizeScale k ℓ*W) (liftOp X (C.paired c e) *ᵥ v) := by
  intro Y p j b T h₀ hT
  have ht := h (j := j+1) (by omega) hT
  rw [orbit,pow_succ,← Matrix.mulVec_mulVec,pow_succ] at ht
  exact ht.trans_eq (by ring)

theorem pass {T : Op H Y X} (h : WordControl C hl c e (m+1) W v)
    (hT : Product (C.alphabet hl) 1 a T) (hc : bracket (C.paired c e) T = 0) :
    WordControl C hl c e m (a*W) (X := Y) (T *ᵥ v) := by
  have he (j : ℕ) : orbit (C.paired c e) (X := Y) (T *ᵥ v) j = T *ᵥ orbit (C.paired c e) v j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [orbit_succ,orbit_succ,ih,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
        sub_eq_zero.mp hc]
  intro Z p j b R h₀ hR
  rw [he,Matrix.mulVec_mulVec]
  exact (h (j := j) (by omega) (hR.mul hT)).trans_eq (by ring)

theorem column (h : WordControl C hl c e (m+1) W v) (hne : c ≠ e) :
    WordControl C hl c e m ((k*ℓ)*W) (X := twice k X) ((C.side false).column X c e *ᵥ v) := by
  apply h.pass
  · simpa only [price,den,ite_eq_right hne] using
      Product.atom (A := C.alphabet hl) (Couple.Array.col X c e)
  simpa [hne.symm] using C.column_comm X c e c e

end WordControl

end QuantumSwitch.Accuracy.Optimal.Moments
