import Accuracy.Optimal.Moments.Dress

/-! # Each marked derivative acts either on the reverse power or on the density -/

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

theorem dressed_diff (h : SymbolLaw C M) (hne : c ≠ e) (m n : ℕ) (K : CMatrix (Data k))
    (i j : Fin k) :
    Tangent (fun z => dressed C c e m n M (flowAt (c,i) (e,j) K z))
      ((m:ℂ) • ((C.side false).glint c e K i j * dressed C c e (m-1) n M K) +
        dressed C c e m n M K * (C.side true).unit (c,i) (e,j)) := by
  let R := C.side false
  have hc : Commute (R.glint c e K i j) (R.lamp e c (flowAt (c,i) (e,j) K 0)) := by
    rw [flowAt_zero]; exact R.glint_comm hne _ _ _
  have ht := ((R.lamp_active c e K i j).powers hc m).mul
    (((R.lamp_flat hne K i j).static n).mul (h.deriv (c,i) (e,j) K))
  simpa only [flowAt_zero,Matrix.zero_mul,zero_add,Matrix.smul_mul,Matrix.mul_assoc,R,dressed]
    using! ht

def markedDiff (C : Couple k H) (c e : Bit) (m n : ℕ)
    (M : CMatrix (Data k) → CMatrix H) (E : CMatrix (Data k) → CMatrix X)
    (i j : Fin k) (K : CMatrix (Data k)) : CMatrix (X × H) :=
  (m:ℂ) • (liftOp X ((C.side false).glint c e K i j) * rawMoment C c e (m-1) n M E K) +
    rawMoment C c e m n M E K * liftOp X ((C.side true).unit (c,i) (e,j))

theorem marked_diff (h : SymbolLaw C M) (he : Decoration c l E) (hne : c ≠ e)
    (m n : ℕ) (i j : Fin k) (K : CMatrix (Data k)) :
    Tangent (fun z => rawMoment C c e m n M E (flowAt (c,i) (e,j) K z))
      (markedDiff C c e m n M E i j K) := by
  have ht := (he.flat hne i j K).kron (dressed_diff h hne m n K i j)
  simp only [flowAt_zero,Matrix.zero_kronecker,zero_add,Matrix.kronecker_add,Matrix.kronecker_smul]
    at ht
  rw [markedDiff,rawMoment,rawMoment,liftOp,liftOp,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one]
  exact ht

theorem poly_marked (h : SymbolLaw C M) (he : Decoration c l E) (e : Bit) (m n : ℕ)
    (i j : Fin k) :
    PolyK (markedDiff C c e m n M E i j) :=
  (((((PolyK.const _).kron ((C.side false).glint_poly c e i j)).mul
    (poly_raw _ _ _ _ he.poly h.poly)).smul (Algebraic.const _))).add
      ((poly_raw _ _ _ _ he.poly h.poly).mul (PolyK.const _))

end QuantumSwitch.Accuracy.Optimal.Moments
