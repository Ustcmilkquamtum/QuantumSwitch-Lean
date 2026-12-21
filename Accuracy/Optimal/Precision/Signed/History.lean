import Accuracy.Optimal.Precision.Signed.Expense
import Accuracy.Optimal.Precision.WeightedZero

/-! # An operator chosen separately at each private history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable (E : Epoch k K) {W : Type}

def along (E : Epoch k K) (R : ℕ) (W : Type) :
    W × E.state R ≃ (i : E.hist) × W × (E.bank i).bundle R where
  toFun p := ⟨p.2.1,p.1,p.2.2⟩
  invFun p := (p.2.1,⟨p.1,p.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def onHistory (H : E.hist → CMatrix W) (V : BankValue k K R) : CMatrix (W × E.state R) :=
  Iso.perm (Matrix.blockDiagonal' (fun i => H i ⊗ₖ V (E.bank i)))
    (along E R W) (along E R W)

theorem at_history (H : E.hist → CMatrix W) (V : BankValue k K R)
    (a b : W) (i : E.hist) (m n : (E.bank i).bundle R) :
    onHistory E H V (a,⟨i,m⟩) (b,⟨i,n⟩) = H i a b * V (E.bank i) m n := by
  simp [onHistory,Iso.perm,along]

theorem off_history (H : E.hist → CMatrix W) (V : BankValue k K R)
    (a b : W) {i j : E.hist} (h : i ≠ j) (m : (E.bank i).bundle R) (n : (E.bank j).bundle R) :
    onHistory E H V (a,⟨i,m⟩) (b,⟨j,n⟩) = 0 := by
  simp [onHistory,Iso.perm,along,Matrix.blockDiagonal'_apply_ne _ _ _ h]

variable [DecidableEq W]

variable [Fintype W] in
theorem history_le {H : E.hist → CMatrix W} {V : BankValue k K R}
    (hv : ∀ i, 0 ≤ V (E.bank i)) {t : ℝ} (h : ∀ i, H i ≤ t • (1 : CMatrix W)) :
    onHistory E H V ≤ t • ((1 : CMatrix W) ⊗ₖ E.value V) := by
  have hh : onHistory E (fun _ => t • (1 : CMatrix W)) V =
      t • ((1 : CMatrix W) ⊗ₖ E.value V) := by
    ext ⟨a,i,m⟩ ⟨b,j,n⟩
    by_cases he : i = j
    · subst j
      rw [at_history]
      simp [Epoch.value,Complex.real_smul,mul_assoc]
    · rw [off_history E _ _ _ _ he]
      simp [Epoch.value,Matrix.blockDiagonal'_apply_ne _ _ _ he]
  rw [← hh]
  exact Iso.perm_mono _ (Sector.mono fun i => Iso.right_mono (h i) (hv i))

theorem history_sum (H : E.hist → CMatrix W) (V : BankValue k K R) :
    onHistory E (fun i => 1 + H i) V =
      (1 : CMatrix W) ⊗ₖ E.value V + onHistory E H V := by
  ext ⟨a,i,m⟩ ⟨b,j,n⟩
  by_cases he : i = j
  · subst j
    rw [at_history,Matrix.add_apply,Matrix.add_apply,at_history]
    simp [Epoch.value,add_mul]
  · simp [off_history E _ _ _ _ he,Epoch.value,Matrix.blockDiagonal'_apply_ne _ _ _ he]

theorem history_raw (H : E.hist → CMatrix (Record k)) (V : BankValue k K R) :
    Iso.perm (Matrix.blockDiagonal' (fun i : E.Head =>
      ((1 : CMatrix (Raw k)) + extend (H i.2)) ⊗ₖ V (E.bank i.2))) E.prior E.prior =
      onHistory E (fun i => 1 + (effective (K := K) (H i))) V := by
  ext ⟨⟨r,x⟩,i,m⟩ ⟨⟨s,y⟩,j,n⟩
  by_cases hi : i = j
  · subst j
    rw [at_history]
    by_cases hr : r = s
    · subst s
      cases x <;> cases y <;>
        simp [Iso.perm,Epoch.prior,Matrix.one_apply,effective,extend]
    · have he : (r,i) ≠ (s,i) := by simp [hr]
      simp [Iso.perm,Epoch.prior,hr,Matrix.blockDiagonal'_apply_ne _ _ _ he,effective]
  · have he : (r,i) ≠ (s,j) := by simp [hi]
    rw [off_history E _ _ _ _ hi]
    simp [Iso.perm,Epoch.prior,Matrix.blockDiagonal'_apply_ne _ _ _ he]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
