import Accuracy.Optimal.Precision.ErrorControl

/-!
# Norm hypotheses sufficient for the differentiated forms
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Film Target MarkArray

namespace Wave

variable {X : Type} [Fintype X] [DecidableEq X] [NeZero k]
    (x y : Wave k K X) (a : Tag K) (G : Geometry k) (O : Angles k K)
    (P M : MarkArray k X) {ε R : ℝ}

def Correct (x : Wave k K X) (a : Tag K) (b c : Bit) (ε : ℝ) :=
  (x.field - project a b c x.field).mass ≤ ε

theorem bound_ab (D : CMatrix X) (hd : Dᴴ = D) (he : ε * R ≤ 1/524288)
    (hx : x.Correct a 0 0 ε) (hy : y.Correct a 0 1 ε)
    (hfx : latent D x.field = x.field) (hfy : latent D y.field = y.field)
    (hz : x.field.duet (y.ab 0 1 P M) = 0)
    (hf : (latent D (y.ab 0 1 P M)).mass ≤ R)
    (hr : (latent D (x.ab 1 0 (dual P) (dual M))).mass ≤ R) :
    ‖reward x y 0 1 P (top a) - reward x y 0 1 M (side a)‖ ≤ 1/64 := by
  have et := transfer_ab x y a 0 1 P M (by decide)
  have hc : (project a 0 0 y.field).mass ≤ ε :=
    (wrong_mass a 0 0 1 y.field (by decide)).trans hy
  have hn := (project a 0 0 y.field).mass_nonneg.trans hc
  unfold Correct at hx
  have ha := small_pair he (hx.trans (show ε ≤ 16*ε by linarith)) hf
  have hb := small_adjoint_pair he hr (hc.trans (show ε ≤ 16*ε by linarith))
  have hm := fix_residual a 0 0 D x.field hfx
  have hn' := fix_project a 0 0 D y.field hfy
  rw [latent_adj,hd,hm] at ha
  rw [← hd,← latent_adj,hn'] at hb
  rw [hz] at et
  rw [show reward x y 0 1 P (top a) - reward x y 0 1 M (side a) =
      -((x.field-project a 0 0 x.field).duet (y.ab 0 1 P M) +
      (x.ab 1 0 (dual P) (dual M)).duet (project a 0 0 y.field)) by linear_combination -et,
    norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add ha hb).trans (by norm_num))

theorem bound_ba (he : ε * R ≤ 1/524288)
    (hx : x.Correct a 1 0 ε) (hy : y.Correct a 1 1 ε)
    (hz : ‖x.field.duet (y.ba 0 1 G O M)‖ ≤ 1/32)
    (hf : (y.ba 0 1 G O M).mass ≤ R)
    (hr : (x.ba 1 0 G O (dual M)).mass ≤ R) :
    ‖reward x y 0 1 M (back a)‖ ≤ 1/16 := by
  have et := transfer_ba x y a 0 1 G O M (by decide)
  have hc : (project a 1 0 y.field).mass ≤ ε :=
    (wrong_mass a 1 0 1 y.field (by decide)).trans hy
  have hn := (project a 1 0 y.field).mass_nonneg.trans hc
  unfold Correct at hx
  have ha := small_pair he (hx.trans (show ε ≤ 16*ε by linarith)) hf
  have hb := small_adjoint_pair he hr (hc.trans (show ε ≤ 16*ε by linarith))
  rw [show reward x y 0 1 M (back a) =
    x.field.duet (y.ba 0 1 G O M) -
      ((x.field-project a 1 0 x.field).duet (y.ba 0 1 G O M) +
      (x.ba 1 0 G O (dual M)).duet (project a 1 0 y.field)) by linear_combination -et]
  exact (norm_sub_le _ _).trans ((add_le_add hz
    ((norm_add_le _ _).trans (add_le_add ha hb))).trans (by norm_num))

end Wave

end QuantumSwitch.Accuracy.Optimal.Precision
