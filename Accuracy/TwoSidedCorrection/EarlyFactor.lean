import Accuracy.TwoSidedCorrection.EarlyRecords

/-!
# The early contraction has identity action on every private word

This is at the level of the rectangular Bell operator and its full
Young cutoff, before the port moments are used.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary
open scoped Kronecker

noncomputable section

variable {T E γ : Type} {n : ℕ}

def inputFrame (n : ℕ) (T E γ : Type) :=
  (joinTarget T (joinInput n T E γ)).trans (earlyInput n T E γ)

def outputFrame (n : ℕ) (T E γ : Type) :=
  (joinTarget T (joinOutput n T E γ)).trans (earlyOutput n T E γ)

theorem joinWords_apply {ι : Type} (x : (ι → T × T × Unit) × (ι → E)) (j : ι) :
    joinWords ι T E x j = ((x.1 j).1,(x.1 j).2.1,x.2 j) := rfl

theorem pairWords_eq (u v : Words n T) (w z : Words n E) :
    (fun i => (u i,w i)) = (fun i => (v i,z i)) ↔ u = v ∧ w = z := by
  constructor
  · intro h
    exact ⟨funext fun j => congrArg Prod.fst (congrFun h j),
      funext fun j => congrArg Prod.snd (congrFun h j)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

variable [Fintype T] [DecidableEq T] [DecidableEq E] [DecidableEq γ]

theorem C_factor :
    (C n T (T × E) γ).submatrix (outputFrame n T E γ) (inputFrame n T E γ) =
      (C n T (T × Unit) Unit).submatrix (earlyOutput n T Unit Unit) (earlyInput n T Unit Unit) ⊗ₖ
        (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ) := by
  ext ⟨⟨x,_,_,⟨i,u⟩⟩,g,z⟩ ⟨⟨y,_,v⟩,h,w⟩
  have he := private_iff i w z
  change C n T (T × E) γ (⟨i, joinWords _ T E (u,others i z)⟩,(x,z i),g)
    ((y,h),joinWords _ T E (v,w)) =
    C n T (T × Unit) Unit (⟨i,u⟩,(x,()),()) ((y,()),v) *
      (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ) (g,z) (h,w)
  simp [C, average, stack, bell, Matrix.one_apply, others_join, joinWords_apply]
  split_ifs <;> grind

theorem cut_factor (L : ℕ) :
    (earlyCut T (T × E) γ n L).submatrix (inputFrame n T E γ) (inputFrame n T E γ) =
      (earlyCut T (T × Unit) Unit n L).submatrix
        (earlyInput n T Unit Unit) (earlyInput n T Unit Unit) ⊗ₖ
        (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ) := by
  ext ⟨⟨x,_,u⟩,g,z⟩ ⟨⟨y,_,v⟩,h,w⟩
  change earlyCut T (T × E) γ n L ((x,g),joinWords _ T E (u,z)) ((y,h),joinWords _ T E (v,w)) =
    earlyCut T (T × Unit) Unit n L ((x,()),u) ((y,()),v) *
      (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ) (g,z) (h,w)
  simp [earlyCut, liftCut, separate, Matrix.one_apply, joinWords_apply, pairWords_eq]
  split_ifs <;> grind

variable [Fintype E] [Fintype γ]

theorem early_factor (L : ℕ) :
    (earlyAverage n L T E γ).submatrix (joinTarget T (joinOutput n T E γ))
      (joinTarget T (joinInput n T E γ)) =
      earlyAverage n L T Unit Unit ⊗ₖ (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ) := by
  change (C n T (T × E) γ * earlyCut T (T × E) γ n L).submatrix
    (outputFrame n T E γ) (inputFrame n T E γ) = _
  rw [← Matrix.submatrix_mul_equiv _ _ _ (inputFrame n T E γ), C_factor, cut_factor,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_mul_equiv]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Program
