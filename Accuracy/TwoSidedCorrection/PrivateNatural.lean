import Accuracy.TwoSidedCorrection.EarlyRecords

/-!
# Spectator maps between two different private spaces

A frame displays each actual register as a visible part followed by a
private part. Rectangular spectator maps can insert or select a record.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary
open scoped Kronecker

noncomputable section

variable {T α β κ η α₁ α₂ β₁ β₂ : Type}

theorem ext_frame {A B : Matrix α β ℂ} (e : α₁ ≃ α) (f : β₁ ≃ β)
    (h : A.submatrix e f = B.submatrix e f) : A = B := by
  ext x y
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using
    congrFun (congrFun h (e.symm x)) (f.symm y)

def onRecord [DecidableEq α] (i : (α × κ) ≃ α₁) (j : (α × η) ≃ α₂)
    (w : Matrix η κ ℂ) := (spectator α w).submatrix j.symm i.symm

theorem frame_apply [DecidableEq T] [DecidableEq α]
    (i : (α × κ) ≃ α₁) (j : (α × η) ≃ α₂) (w : Matrix η κ ℂ) :
    (spectator T (onRecord i j w)).submatrix (joinTarget T j) (joinTarget T i) =
      spectator (T × α) w := by
  ext ⟨⟨x,a⟩,z⟩ ⟨⟨y,b⟩,u⟩
  change (1 : Matrix T T ℂ) x y * spectator α w (j.symm (j (a,z))) (i.symm (i (b,u))) = _
  simp [spectator, Matrix.one_apply, ite_and, ite_mul]
  split_ifs <;> rfl

variable [DecidableEq T] [DecidableEq α] [DecidableEq β] [DecidableEq κ] [DecidableEq η]
    [Fintype T] [Fintype α] [Fintype β] [Fintype κ] [Fintype η]
    [Fintype α₂] [Fintype β₁]

theorem record_natural {A : Matrix (T × β₁) (T × α₁) ℂ}
    {B : Matrix (T × β₂) (T × α₂) ℂ} {M : Matrix (T × β) (T × α) ℂ}
    {i : (α × κ) ≃ α₁} {j : (α × η) ≃ α₂} {u : (β × κ) ≃ β₁} {v : (β × η) ≃ β₂}
    (ha : A.submatrix (joinTarget T u) (joinTarget T i) = M ⊗ₖ (1 : Matrix κ κ ℂ))
    (hb : B.submatrix (joinTarget T v) (joinTarget T j) = M ⊗ₖ (1 : Matrix η η ℂ))
    (w : Matrix η κ ℂ) :
    B * spectator T (onRecord i j w) = spectator T (onRecord u v w) * A := by
  apply ext_frame (joinTarget T v) (joinTarget T i)
  rw [← Matrix.submatrix_mul_equiv _ _ _ (joinTarget T j), hb, frame_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ (joinTarget T u), ha, frame_apply]
  simp only [spectator, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end

end QuantumSwitch.Accuracy.TwoSided.Program
