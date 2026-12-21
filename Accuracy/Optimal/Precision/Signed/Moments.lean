import Accuracy.Optimal.Precision.Signed.Scale
import Accuracy.Optimal.Precision.Signed.Density
import Accuracy.Optimal.Precision.Signed.Account
import Accuracy.Optimal.Moments.Unitary

/-! # The signed exponential moment for every external frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] {C : Circuit k K (2*q)}
    (S : Setting k K q R) (a : Tag K) (M : Experiment C) (F : Frames k K) (p : Trial K)

variable (U : Basis k)

theorem process_weight : weight ((process S a M F p).run U) = 1 :=
  ((S.campaign a).split M.deck S.G S.O F
    (M.start (S.campaign a) (S.start a) p) |>.run_weight U).trans
      (M.start_weight (S.campaign a) (S.start a) p)

theorem process_moment {c B : ℝ} (hc : 0 < c) (hk : 32*B^2 ≤ (k:ℝ))
    (hL : Real.sqrt k ≤ load q k) (D : Setting k K q (radius k q c))
    (hB : D.B = B) (I : Finset (Fin q)) :
    SignedMoment (density (Parity.color I ((process D a M F p).run U)))
      (rate K c B) (timed q k) := by
  subst B
  obtain ⟨ht,ht',hs,_⟩ := Signed.tune (show 0 < (k:ℝ) by exact_mod_cast NeZero.pos k)
    (one_load hL) (by norm_num : (0:ℝ) < 1/2) le_rfl
  have hg : 0 ≤ gain (timed q k) := (control_gain ht.le ht').1
  have ha : 0 ≤ chargeRate k D.B (gain (timed q k)) := by unfold chargeRate; positivity
  have hb : chargeRate k D.B (gain (timed q k)) ≤ 1/4 := charge_le hk ht.le ht'
  exact all_moments (fun u v => ⟨circuit D a M F p U u v hg ha hb⟩)
    (by unfold burn; positivity) hs (total_cost K hc hL ht.le ht' D.B) I


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
