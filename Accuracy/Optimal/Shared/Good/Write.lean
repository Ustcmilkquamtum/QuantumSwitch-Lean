import Accuracy.Optimal.Shared.Good.Pair

/-! # The private input bound after fixing the initial memory -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K : ℕ} {P : Recording k K q} {A : CMatrix (Release k)}
  {W : ∀ t, CMatrix (P.live t)} {V : ∀ s, CMatrix (P.mid s)}

theorem Ledger.write_le (H : Ledger P A W V) (d : P.live 0) {a : ℝ}
    (hs : (W 0 d d).re ≤ a) (hw : 1 ≤ W 0) :
    Iso.back (P.write d) (power q A ⊗ₖ W (Fin.last q)) ≤
      a • (1 : CMatrix (Fin (2*q) → Env k K)) := by
  let f : (Fin (2*q) → Env k K) → History k K q × P.live 0 :=
    fun h => (pairs _ q h,d)
  have he :
      Iso.back (P.write d) (power q A ⊗ₖ W (Fin.last q)) =
      (Iso.back (P.spool (Fin.last q)) (power q A ⊗ₖ W (Fin.last q))).submatrix f f := by
    ext x y
    simp [Iso.back,Recording.write,Recording.privateMatrix,Iso.perm,Matrix.mul_apply,f]
  rw [he]
  have hh := H.spool_le (Fin.last q)
  have hl : (Iso.back (P.spool (Fin.last q)) (power q A ⊗ₖ W (Fin.last q))).submatrix f f ≤
      ((1 : CMatrix (History k K q)) ⊗ₖ W 0).submatrix f f :=
    (Matrix.le_iff.mp hh).submatrix f
  apply hl.trans
  have hz : ((1 : CMatrix (History k K q)) ⊗ₖ W 0).submatrix f f =
      (W 0 d d).re • (1 : CMatrix (Fin (2*q) → Env k K)) := by
    have hr : ((W 0 d d).re : ℂ) = W 0 d d := by
      have ha := congrArg (fun D => D d d) ((zero_le_one.trans hw).posSemidef.isHermitian.eq)
      simp only [Matrix.conjTranspose_apply] at ha
      have hb := congrArg Complex.im ha
      simp only [Complex.star_def,Complex.conj_im] at hb
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
    ext x y
    simp [f,Matrix.one_apply,Complex.real_smul,hr,ite_mul]
  rw [hz]
  exact smul_le_smul_of_nonneg_right hs zero_le_one

end QuantumSwitch.Accuracy.Optimal.Shared.Good
