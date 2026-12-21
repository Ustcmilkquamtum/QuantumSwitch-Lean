import Accuracy.Optimal.Moments.Decoration
import Accuracy.Optimal.Moments.InsertPrice
import Accuracy.Optimal.Moments.SymbolLaw

/-! # Directional derivative of a polynomially weighted measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {C : Couple k H} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

variable (c₀ : Bit) (J : Fin k → Fin k → CMatrix X)
  (hd : ∀ (i j : Fin k) K, Tangent (fun z => E (flowAt (c₀,i) (c₀,j) K z)) (E K * J i j))
  (h : SymbolLaw C M)

def combined (E : CMatrix (Data k) → CMatrix X) (M : CMatrix (Data k) → CMatrix H)
    (K : CMatrix (Data k)) : CMatrix (X × H) := E K ⊗ₖ M K

def duplicate (E : CMatrix (Data k) → CMatrix X)
    (K : CMatrix (Data k)) : CMatrix (more k X) := (1 : CMatrix (Fin k)) ⊗ₖ E K

include hd h in
theorem duplicate_diff (i j : Fin k) (K : CMatrix (Data k)) :
    Tangent (fun z => combined (duplicate E) M (flowAt (c₀,i) (c₀,j) K z))
      (combined (duplicate E) M K *
        (spect H (repeatGen X J i j) + liftOp (more k X) ((C.side true).unit (c₀,i) (c₀,j)))) := by
  have ht := ((hd i j K).tensor_left (Fin k)).kron (h.deriv (c₀,i) (c₀,j) K)
  simp only [flowAt_zero] at ht
  rw [combined,spect,liftOp,repeatGen,duplicate,Matrix.mul_add,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.mul_one,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one]
  exact ht

include hd h in
theorem duplicate_mean (he : PolyK E) (i j : Fin k) :
    MeanK (fun K => K (c₀,i) (c₀,j) • combined (duplicate E) M K) =
      MeanK (combined (duplicate E) M) *
        tile (Y := more k X) (X := more k X) (insertion C X c₀ J) i j := by
  have hf : PolyK (combined (duplicate E) M) := ((PolyK.const _).kron he).kron h.poly
  rw [meanK_ibp hf (duplicate_diff c₀ J hd h j i),meanK_right hf,
    insertion_tile]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]

omit [Fintype H] [DecidableEq H] in
theorem duplicate_extra (E : CMatrix (Data k) → CMatrix X) (M : CMatrix (Data k) → CMatrix H) :
    MeanK (combined (duplicate E) M) = extra k (X := X) (Y := X) (MeanK (combined E M)) := by
  ext ⟨⟨i,x⟩,u⟩ ⟨⟨j,y⟩,v⟩
  by_cases hij : i = j <;> simp [MeanK,meanMat,extra,combined,duplicate,Matrix.one_apply,hij]

end QuantumSwitch.Accuracy.Optimal.Moments
