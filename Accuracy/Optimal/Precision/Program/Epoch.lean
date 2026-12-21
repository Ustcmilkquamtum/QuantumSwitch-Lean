import Accuracy.Optimal.Precision.Program.Box
import Accuracy.Optimal.Precision.DuetTape

/-! # Accounting on the adaptive private history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

variable (E : Epoch k K)

theorem before_value (U : CMatrix (Raw k)) (V : BankValue k K R) :
    ((1 : CMatrix (Reset k K)) ⊗ₖ U) ⊗ₖ E.value V =
      Iso.perm (Matrix.blockDiagonal' (fun i : E.Head =>
        U ⊗ₖ V (E.bank i.2))) E.prior E.prior := by
  ext ⟨⟨r,x⟩,i,m⟩ ⟨⟨s,y⟩,j,n⟩
  by_cases hi : i = j
  · subst j
    by_cases hr : r = s
    · subst s
      simp [Epoch.value,Iso.perm,Epoch.prior]
    · have he : (r,i) ≠ (s,i) := by simp [hr]
      simp [Epoch.value,Iso.perm,Epoch.prior,hr,Matrix.blockDiagonal'_apply_ne _ _ _ he]
  · have he : (r,i) ≠ (s,j) := by simp [hi]
    simp [Epoch.value,Iso.perm,Epoch.prior,Matrix.blockDiagonal'_apply_ne _ _ _ he,
      Matrix.blockDiagonal'_apply_ne _ _ _ hi]

theorem step_le (F : E.Flow R) {U : CMatrix (Raw k)} {V : BankValue k K R}
    (h : ∀ i, (F i).pull 1 V ≤ U ⊗ₖ V (E.bank i)) :
    Iso.back (E.step F) ((1 : CMatrix (Release k)) ⊗ₖ (E.advance F).value V) ≤
      ((1 : CMatrix (Reset k K)) ⊗ₖ U) ⊗ₖ E.value V := by
  rw [E.step_back,before_value]
  exact Iso.perm_mono _ (Sector.mono (fun i => h i.2))

theorem scalar_diag (d : Bank k K → ℝ) :
    E.value (R := R) (fun D => d D • 1) =
      Matrix.diagonal (fun m : E.state R => (d (E.bank m.1) : ℂ)) := by
  ext ⟨i,m⟩ ⟨j,n⟩
  by_cases hi : i = j
  · subst j
    simp [Epoch.value,Matrix.diagonal_apply,Matrix.one_apply,Complex.real_smul]
  · have he : (⟨i,m⟩ : E.state R) ≠ ⟨j,n⟩ := by simp [hi]
    simp [Epoch.value,he,Matrix.blockDiagonal'_apply_ne _ _ _ hi]

theorem scalar_lower (g : Bit) (hr : 0 < R) (hw : lengthSq w = 1) :
    Matrix.diagonal (fun m : E.state R => (penalty R g w (1/4) (E.bank m.1) : ℂ)) ≤
      E.value (budget R g w (1/4)) := by
  rw [← scalar_diag]
  exact Sector.mono (fun i => lower hr hw.le (by norm_num) le_rfl _)

theorem value_nonneg (g : Bit) (hr : 0 < R) (hw : lengthSq w = 1) :
    0 ≤ E.value (budget R g w (1/4)) := by
  apply le_trans _ (scalar_lower E g hr hw)
  rw [Matrix.nonneg_iff_posSemidef,Matrix.posSemidef_diagonal_iff]
  exact fun _ => Complex.zero_le_real.mpr (Real.exp_pos _).le

variable [NeZero k] [NeZero K] (S : Setting k K q R) (a : Fin q → Option (Tag K))

def live (g : Bit) (w : Fin k → ℂ) (t : Fin (q+1)) : CMatrix ((S.double a).live t) :=
  (S.opened a t).memory (budget R g w (1/4))

def mid (g : Bit) (w : Fin k → ℂ) (s : Fin q) : CMatrix ((S.double a).mid s) :=
  (S.openedMid a s).memory (budget R g w (1/4))

theorem step_A (g : Bit) (w : Fin k → ℂ) (s : Fin q) :
    Iso.back ((S.double a).A s) ((1 : CMatrix (Release k)) ⊗ₖ mid S a g w s) =
      (1 : CMatrix (Env k K)) ⊗ₖ live S a g w s.castSucc := by
  let W := S.opened a s.castSucc
  exact W.epoch.step_eq (W.first S s.isLt.le s.isLt.le (a s))
    (U := 1) (V := budget R g w (1/4))
    (fun i => routeA_budget S _ (W.allowed s.isLt.le s.isLt.le i) _)

theorem step_B (g : Bit) (hr : k ≤ R) (hw : lengthSq w = 1) (s : Fin q) :
    Iso.back ((S.double a).B s) ((1 : CMatrix (Release k)) ⊗ₖ live S a g w s.succ) ≤
      guard K g w ⊗ₖ mid S a g w s := by
  let W := S.openedMid a s
  exact step_le W.epoch W.second (U := 1 - drain g w (1/4)) (V := budget R g w (1/4))
    (fun i => routeB_budget S _ (W.allowed s.isLt s.isLt.le i) g hr hw.le (by norm_num) le_rfl)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
