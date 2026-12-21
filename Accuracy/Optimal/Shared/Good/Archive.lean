import Accuracy.Optimal.Shared.Good.Steps

/-! # A uniform directional bound before any physical input is supplied -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision
variable {K R : ℕ}

def archive {P : Recording k K q} {d : P.live 0} {T : DoubleTape k K q}
    (Z : T.Identifies P d) (U V : CMatrix (Tape k q)) : CMatrix P.Archive :=
  U ⊗ₖ past (Z.live (Fin.last q)) V (1 : CMatrix T.End)

theorem power_zero {X : Type} [DecidableEq X] (A : CMatrix X) :
    power 0 A = (1 : CMatrix (Words 0 X)) := by
  classical
  ext i j
  simp [power,Words.tensor_entry,Matrix.one_apply,Subsingleton.elim i j]

theorem past_one {D X M : Type} [DecidableEq D] [DecidableEq X] [DecidableEq M]
    (e : X × M ≃ D) : past e 1 1 = 1 := by
  rw [past,Matrix.one_kronecker_one]
  exact submatrix_one_equiv e.symm

theorem past_lower {D X M : Type} [Fintype X] [Fintype M] [Fintype D]
    (e : X × M ≃ D) {A : CMatrix X} (ha : 0 ≤ A)
    {U V : CMatrix M} (h : U ≤ V) : past e A U ≤ past e A V :=
  Iso.perm_mono _ (Iso.left_mono ha h)

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (a : Fin q → Option (Tag K)) {v : Fin k → ℂ} (hv : weight v = 1)
  {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)

include hv ha hb

theorem archive_le {b : Bit} {A B : CMatrix (Release k)} (hA : A ≤ test b v η)
    (hB : B ≤ test 1 v η) (hA' : 0 ≤ A) (hB' : 0 ≤ B) :
    Iso.back ((S.protocol a).write (S.init a))
      (archive (S.identify a) (power q A) (power q B)) ≤
      Real.exp (Fintype.card (Key K) * (6*η*R)) • 1 := by
  have hw := recorded S a hv ha hb hA hB hA' hB'
  apply (Iso.back_mono _ (Iso.left_mono (power_positive hA'.posSemidef).nonneg
    (past_lower _ (power_positive hB'.posSemidef).nonneg
      (live_lower S a hv ha hb (Fin.last q))))).trans
  apply hw.write_le
  · let e := (S.identify a).live 0
    have he : e.symm (S.init a) = ((fun _ => none),(S.double a).start) :=
      e.symm_apply_eq.mpr (S.identify a).start.symm
    change (power 0 B (e.symm (S.init a)).1 (e.symm (S.init a)).1 *
      live S a hv (η:=η) 0 (e.symm (S.init a)).2 (e.symm (S.init a)).2).re ≤ _
    have hx (x : Tape k (0 : Fin (q+1)).val) : power 0 B x x = 1 := by
      rw [power_zero]
      exact one_apply_eq _
    rw [hx,one_mul,he]
    exact initial S a hv ha hb
  · change 1 ≤ past _ (power 0 B) (live S a hv (η:=η) 0)
    rw [power_zero]
    exact (past_one ((S.identify a).live 0)).symm.le.trans (past_lower _ (zero_le_one : 0 ≤ (1 : CMatrix (Tape k 0))) (live_lower S a hv ha hb 0))

end QuantumSwitch.Accuracy.Optimal.Shared.Good
