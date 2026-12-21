import Accuracy.Optimal.Shared.Good.View
import Accuracy.Optimal.Precision.Attach

/-! # Extending a tape projection by the comb's environment -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision Precision.PhysicalPlan

variable {K : ℕ} (C : Precision.Circuit k K (2*q)) (P : Recording k K q)
  (d : P.live 0)

def embed (V : CMatrix P.Archive) : CMatrix (P.HistorySpace C.env) :=
  Iso.perm (V ⊗ₖ (1 : CMatrix C.env)) (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

theorem embed_compl (V : CMatrix P.Archive) : embed C P (1-V) = 1 - embed C P V := by
  rw [embed,embed,kron_sub,Matrix.one_kronecker_one]
  ext i j
  simp only [Iso.perm,Matrix.of_apply,Matrix.sub_apply,Matrix.one_apply,
    Equiv.apply_eq_iff_eq]

theorem embed_proj {V : CMatrix P.Archive} (hp : IsStarProjection V) :
    IsStarProjection (embed C P V) := by
  constructor
  · change embed C P V * embed C P V = _
    rw [embed,Iso.perm_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      hp.isIdempotentElem.eq]
  change (embed C P V)ᴴ = _
  have hh : (embed C P V)ᴴ =
      Iso.perm (V ⊗ₖ (1 : CMatrix C.env))ᴴ (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := rfl
  rw [hh,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    show Vᴴ = V from hp.isSelfAdjoint]
  rfl

theorem embed_bound {V : CMatrix P.Archive} {r : ℝ}
    (hw : Iso.back (P.write d) V ≤ r • 1) :
    Iso.back (P.capture d C).W (embed C P V) ≤ r • 1 := by
  rw [Recording.capture,embed]
  dsimp only
  rw [Iso.back_perm,Iso.back_kronecker,Iso.back_one (by simp)]
  have hh := Iso.right_mono hw (zero_le_one : 0 ≤ (1 : CMatrix C.env))
  rw [Matrix.smul_kronecker,Matrix.one_kronecker_one] at hh
  exact hh

variable {C P d} (L : PhysicalPlan C P d)

theorem embed_view (isA : Bool) (U : CMatrix (Tape k q)) :
    embed C P (view L.display isA U) =
      if isA then leftTape C P U else L.rightTape (fun _ => U) := by
  ext ⟨x,s,e⟩ ⟨y,t,f⟩
  cases isA
  · simp [embed,view,archive,past,PhysicalPlan.rightTape,PhysicalPlan.unroll,Iso.perm,
      Transcript.control_entry,Matrix.one_apply,ite_and,ite_mul,mul_ite]
  simp [embed,view,archive,past_one,PhysicalPlan.leftTape,Iso.perm,
    Matrix.one_apply,ite_and,mul_ite]
  split_ifs <;> simp_all

end QuantumSwitch.Accuracy.Optimal.Shared.Good
