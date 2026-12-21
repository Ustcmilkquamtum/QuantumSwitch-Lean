import Accuracy.Optimal.Moments.Flow

/-! # Lie algebra action on a tensor word with a spectator -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared
open scoped Kronecker

variable {T : Type} [DecidableEq T] {n : ℕ}

def letters (n : ℕ) (X : Type) [DecidableEq X] :
    CMatrix T →ₗ[ℂ] CMatrix (Words n T × X) where
  toFun A := collectiveOp n A ⊗ₖ (1 : CMatrix X)
  map_add' A B := by
    have h (s : Fin n) : atSite s (A + B) = atSite s A + atSite s B := by
      ext
      simp only [atSite_entry,Matrix.add_apply,add_mul]
    ext
    simp [collectiveOp,h,Finset.sum_add_distrib,add_mul]
  map_smul' a A := by
    have h (s : Fin n) : atSite s (a • A) = a • atSite s A := by
      ext
      simp [atSite_entry]
    ext
    simp [collectiveOp,h,← Finset.smul_sum,mul_assoc]

variable (n) (X : Type) [DecidableEq X]

theorem letters_def (A : CMatrix T) :
    letters n X A = collectiveOp n A ⊗ₖ (1 : CMatrix X) := rfl

theorem letters_adjoint (A : CMatrix T) :
    (letters n X A)ᴴ = letters n X Aᴴ := by
  simp only [letters_def,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,collectiveOp,
    Matrix.conjTranspose_sum,atSite,Words.tensor_adjoint]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  funext t
  by_cases h : t = s <;> simp [h]

variable [Fintype T] [Fintype X]

theorem site_mul (s : Fin n) (A B : CMatrix T) :
    atSite s A * atSite s B = atSite s (A * B) := by
  rw [atSite,atSite,atSite,Words.tensor_mul]
  congr 1
  funext t
  by_cases h : t = s <;> simp [h]

theorem site_commute {s t : Fin n} (h : s ≠ t) (A B : CMatrix T) :
    Commute (atSite s A) (atSite t B) := by
  unfold Commute SemiconjBy atSite
  rw [Words.tensor_mul,Words.tensor_mul]
  congr 1
  funext i
  by_cases hi : i = s
  · subst i; simp [h]
  · simp [hi]

theorem letters_lie (A B : CMatrix T) :
    letters n X A * letters n X B - letters n X B * letters n X A =
      letters n X (A * B - B * A) := by
  have hc : collectiveOp n A * collectiveOp n B - collectiveOp n B * collectiveOp n A =
      collectiveOp n (A * B - B * A) := by
    unfold collectiveOp
    rw [Matrix.sum_mul,Matrix.sum_mul]
    simp only [Matrix.mul_sum]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single s]
    · rw [site_mul,site_mul]
      ext
      simp only [atSite_entry,Matrix.sub_apply,sub_mul]
    · intro t _ ht
      exact sub_eq_zero.mpr (site_commute n (Ne.symm ht) A B).eq
    · simp
  rw [letters_def,letters_def,letters_def,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,← hc]
  ext
  simp [sub_mul]

theorem letters_commute {A B : CMatrix T} (h : Commute A B) :
    Commute (letters n X A) (letters n X B) := by
  apply sub_eq_zero.mp
  rw [letters_lie,h.eq,sub_self,map_zero]

end QuantumSwitch.Accuracy.Optimal.Moments
