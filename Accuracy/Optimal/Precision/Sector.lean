import Accuracy.Optimal.Precision.Pull

/-!
# Orthogonal sectors of a private history
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Sector

variable {I : Type} [Fintype I] [DecidableEq I]
  {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem mono [∀ i, DecidableEq (X i)] {A B : (i : I) → CMatrix (X i)} (h : ∀ i, A i ≤ B i) :
    Matrix.blockDiagonal' A ≤ Matrix.blockDiagonal' B := by
  have he (i : I) : ∃ M : CMatrix (X i), B i - A i = Mᴴ * M :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr (h i))
  choose M hM using he
  have hh : B - A = (fun i => (M i)ᴴ * M i) := funext hM
  rw [Matrix.le_iff,← Matrix.blockDiagonal'_sub,hh, Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [∀ i, Fintype (X i)] in
theorem back (V : (i : I) → CMatrix (Y i)) (M : (i : I) → Matrix (Y i) (X i) ℂ) :
    Iso.back (Matrix.blockDiagonal' M) (Matrix.blockDiagonal' V) =
      Matrix.blockDiagonal' (fun i => Iso.back (M i) (V i)) := by
  rw [Iso.back, Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]
  rfl

variable {T : Type}

def fan (M : (i : I) → Matrix (Y i) T ℂ) : Matrix (Σ i, Y i) T ℂ :=
  Matrix.of fun y x => M y.1 y.2 x

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Y i)] in
theorem fan_entry (M : (i : I) → Matrix (Y i) T ℂ) (i : I) (y : Y i) (x : T) :
    fan M ⟨i,y⟩ x = M i y x := rfl

theorem fan_back (M : (i : I) → Matrix (Y i) T ℂ) (V : (i : I) → CMatrix (Y i)) :
    Iso.back (fan M) (Matrix.blockDiagonal' V) = ∑ i, Iso.back (M i) (V i) := by
  ext x y
  simp only [Iso.back,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_sigma,
    Matrix.conjTranspose_apply,fan_entry]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j hj
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]

def swap (T : Type) (Y : I → Type) : T × (Σ i, Y i) ≃ Σ i, T × Y i where
  toFun p := ⟨p.2.1,p.1,p.2.2⟩
  invFun p := (p.2.1,⟨p.1,p.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [∀ i, Fintype (Y i)] in
theorem fan_kronecker (U : CMatrix T) (V : (i : I) → CMatrix (Y i)) :
    U ⊗ₖ Matrix.blockDiagonal' V =
      Iso.perm (Matrix.blockDiagonal' (fun i => U ⊗ₖ V i))
        (swap T Y) (swap T Y) := by
  ext ⟨r,i,x⟩ ⟨s,j,y⟩
  by_cases he : i = j
  · subst j
    simp [Iso.perm,swap]
  · simp [Iso.perm,swap,Matrix.blockDiagonal'_apply_ne _ _ _ he]

end Sector

end QuantumSwitch.Accuracy.Optimal.Precision
