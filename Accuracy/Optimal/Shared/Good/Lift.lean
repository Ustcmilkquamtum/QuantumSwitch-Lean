import Accuracy.Optimal.Shared.Good.Mask

/-! # Occupied subwords with an external Bell system -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

abbrev Lift (k : ℕ) (s : Mask q) := Fin k × Cell k s

def paired (k q : ℕ) : (Σ s : Mask q, Lift k s) ≃ Tape k q × Fin k where
  toFun z := (inject z.1 z.2.2,z.2.1)
  invFun z := ⟨((layout k q).symm z.1).1,z.2,((layout k q).symm z.1).2⟩
  left_inv := by
    rintro ⟨s,i,x⟩
    dsimp only
    rw [layout_symm]
  right_inv z := Prod.ext ((layout k q).apply_symm_apply _) rfl

def lift (A : ∀ s : Mask q, CMatrix (Lift k s)) : CMatrix (Tape k q × Fin k) :=
  (Matrix.blockDiagonal' A).submatrix (paired k q).symm (paired k q).symm

theorem lift_ext {X : CMatrix (Tape k q × Fin k)} (A : ∀ s : Mask q, CMatrix (Lift k s))
    (hs : ∀ s p z i j, X (inject s p,i) (inject s z,j) = A s (i,p) (j,z))
    (hn : ∀ (s t : Mask q), s ≠ t → ∀ (p : Cell k s) (z : Cell k t) i j,
      X (inject s p,i) (inject t z,j) = 0) : X = lift A := by
  ext x y
  obtain ⟨⟨s,i,p⟩,rfl⟩ := (paired k q).surjective x
  obtain ⟨⟨t,j,z⟩,rfl⟩ := (paired k q).surjective y
  rw [lift,submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  by_cases h : s = t
  · subst t
    rw [blockDiagonal'_apply_eq]
    exact hs s p z i j
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    exact hn s t h p z i j

theorem lift_mul (A B : ∀ s : Mask q, CMatrix (Lift k s)) :
    lift A * lift B = lift fun s => A s * B s := by
  rw [lift,lift,submatrix_mul_equiv,← blockDiagonal'_mul,lift]

theorem lift_adjoint (A : ∀ s : Mask q, CMatrix (Lift k s)) :
    (lift A)ᴴ = lift fun s => (A s)ᴴ := by
  rw [lift,conjTranspose_submatrix,blockDiagonal'_conjTranspose,lift]

theorem lift_mono {A B : ∀ s : Mask q, CMatrix (Lift k s)}
    (h : ∀ s, A s ≤ B s) : lift A ≤ lift B := by
  let D := fun s => CFC.sqrt (B s - A s)
  have he (s : Mask q) : (D s)ᴴ * D s = B s - A s := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _
      (sub_nonneg.mpr (h s))]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (lift D)).nonneg
  rw [lift_adjoint,lift_mul] at hp
  simp only [he] at hp
  change 0 ≤ lift (B-A) at hp
  rw [lift,blockDiagonal'_sub] at hp
  exact sub_nonneg.mp hp

theorem lift_const (a : ℝ) :
    lift (fun s : Mask q => a • (1 : CMatrix (Lift k s))) = a • 1 := by
  change lift (a • (1 : ∀ s : Mask q, CMatrix (Lift k s))) = _
  rw [lift,blockDiagonal'_smul,blockDiagonal'_one,submatrix_smul,Pi.smul_apply,Pi.smul_apply,submatrix_one_equiv]

theorem lift_trim (h : ℕ) :
    trim k q h ⊗ₖ (1 : CMatrix (Fin k)) =
      lift fun s : Mask q => (1 : CMatrix (Fin k)) ⊗ₖ cap (Fin k) (Data k) s.card h := by
  refine lift_ext _ (fun s p z i j => ?_) (fun s t ht p z i j => ?_)
  · rw [Matrix.kroneckerMap_apply,trim,band_same,Matrix.kroneckerMap_apply,mul_comm]
  rw [Matrix.kroneckerMap_apply,trim,band_ne _ ht,zero_mul]

end QuantumSwitch.Accuracy.Optimal.Shared.Good
