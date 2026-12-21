import Accuracy.Optimal.Shared.TapeLayout

/-! # Block matrices in occupied-site coordinates -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
open Lower Moments

variable {k q : ℕ}

def band (A : ∀ s : Mask q, CMatrix (Cell k s)) : CMatrix (Tape k q) :=
  (Matrix.blockDiagonal' A).submatrix (layout k q).symm (layout k q).symm

theorem band_same (A : ∀ s : Mask q, CMatrix (Cell k s)) (s : Mask q)
    (p z : Cell k s) : band A (inject s p) (inject s z) = A s p z := by
  rw [band,submatrix_apply,layout_symm,layout_symm,blockDiagonal'_apply_eq]

theorem band_ne (A : ∀ s : Mask q, CMatrix (Cell k s)) {s t : Mask q} (h : s ≠ t)
    (p : Cell k s) (z : Cell k t) : band A (inject s p) (inject t z) = 0 := by
  rw [band,submatrix_apply,layout_symm,layout_symm,blockDiagonal'_apply_ne _ _ _ h]

theorem band_ext {X : CMatrix (Tape k q)} (A : ∀ s : Mask q, CMatrix (Cell k s))
    (hs : ∀ s p z, X (inject s p) (inject s z) = A s p z)
    (hn : ∀ (s t : Mask q), s ≠ t → ∀ (p : Cell k s) (z : Cell k t),
      X (inject s p) (inject t z) = 0) : X = band A := by
  ext x y
  obtain ⟨⟨s,p⟩,rfl⟩ := (layout k q).surjective x
  obtain ⟨⟨t,z⟩,rfl⟩ := (layout k q).surjective y
  rw [layout_apply,layout_apply]
  by_cases h : s = t
  · subst t
    rw [band_same,hs]
  · rw [band_ne _ h,hn _ _ h]

theorem band_one : band (fun s : Mask q => (1 : CMatrix (Cell k s))) = 1 := by
  change band (1 : ∀ s : Mask q, CMatrix (Cell k s)) = 1
  rw [band,blockDiagonal'_one,submatrix_one_equiv]

theorem band_adjoint (A : ∀ s : Mask q, CMatrix (Cell k s)) :
    (band A)ᴴ = band fun s => (A s)ᴴ := by
  rw [band,conjTranspose_submatrix,blockDiagonal'_conjTranspose,band]

theorem band_mul (A B : ∀ s : Mask q, CMatrix (Cell k s)) :
    band A * band B = band fun s => A s * B s := by
  rw [band,band,submatrix_mul_equiv,← blockDiagonal'_mul,band]

theorem band_sub (A B : ∀ s : Mask q, CMatrix (Cell k s)) :
    band A - band B = band fun s => A s - B s := by
  change band A - band B = band (A-B)
  rw [band,band,band,blockDiagonal'_sub]
  rfl

theorem band_smul (c : ℝ) (A : ∀ s : Mask q, CMatrix (Cell k s)) :
    c • band A = band fun s => c • A s := by
  change c • band A = band (c • A)
  rw [band,band,blockDiagonal'_smul]
  rfl

theorem band_sum {I : Type} [Fintype I] (A : I → ∀ s : Mask q, CMatrix (Cell k s)) :
    ∑ i, band (A i) = band fun s => ∑ i, A i s := by
  refine band_ext _ (fun s p z => ?_) (fun s t h p z => ?_)
  · simp only [Matrix.sum_apply,band_same]
  · simp only [Matrix.sum_apply,band_ne _ h,Finset.sum_const_zero]

theorem band_mono {A B : ∀ s : Mask q, CMatrix (Cell k s)}
    (h : ∀ s, A s ≤ B s) : band A ≤ band B := by
  let D := fun s => CFC.sqrt (B s - A s)
  have he (s : Mask q) : (D s)ᴴ * D s = B s - A s := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _
      (sub_nonneg.mpr (h s))]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (band D)).nonneg
  rw [band_adjoint,band_mul] at hp
  rw [← sub_nonneg,band_sub]
  simpa only [he] using hp

def slice (s : Mask q) (ξ : Tape k q → ℂ) : Cell k s → ℂ := fun p => ξ (inject s p)

theorem slice_band (A : ∀ s : Mask q, CMatrix (Cell k s)) (ξ : Tape k q → ℂ) (s : Mask q) :
    slice s (band A *ᵥ ξ) = A s *ᵥ slice s ξ := by
  funext p
  rw [slice,Matrix.mulVec,dotProduct,← (layout k q).sum_comp,Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp only [layout_apply,band_same,slice,Matrix.mulVec,dotProduct]
  · intro t _ ht
    simp only [layout_apply,band_ne _ (Ne.symm ht),zero_mul,Finset.sum_const_zero]

theorem weight_slices (ξ : Tape k q → ℂ) : weight ξ = ∑ s : Mask q, weight (slice s ξ) := by
  rw [weight,← (layout k q).sum_comp,Fintype.sum_sigma]
  rfl

theorem mass_slices {I : Type} [Fintype I] (A : I → ∀ s : Mask q, CMatrix (Cell k s))
    (m : ℕ) (ξ : Tape k q → ℂ) :
    Column.mass (fun i => band (A i)) m ξ =
      ∑ s : Mask q, Column.mass (fun i => A i s) m (slice s ξ) := by
  induction m generalizing ξ with
  | zero => exact weight_slices ξ
  | succ m ih =>
    simp only [Column.mass_succ,ih,slice_band]
    exact Finset.sum_comm

end QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
