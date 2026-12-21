import Accuracy.Optimal.Precision.Signed.Recovery
import Accuracy.Optimal.Precision.Setting

/-! # The net local increase on a physical A call -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

def pairTest (u v : Axes k) := groups fun c => ray (u.dir c) ⊗ₖ ray (v.dir c)
def rawTest (u v : Axes k) := groups fun c => both (u.dir c) (v.dir c)

def invoice (G : Geometry k) (D : Plan k K) (B : ℝ) (a : Tag K) (u v : Axes k) (γ η : ℝ) :=
  γ • Iso.back (testA G D.C a (ampA K B)) (pairTest u v) -
    η • Iso.back (testA G D.raw a (ampA K B)) (rawTest u v)

theorem amp_le [NeZero K] {B : ℝ} (h : 1 ≤ B) : ‖ampA K B‖^2 ≤ 1 := by
  have hp : 0 < B := by linarith
  have hk : 1 ≤ (((5*K^2 : ℕ) : ℝ)) := by
    exact_mod_cast (show 1 ≤ 5*K^2 by have := NeZero.pos K; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [ampA_sq,div_le_iff₀ (by positivity)]
  exact (inv_le_one_of_one_le₀ hk).trans (by nlinarith)

theorem physical [NeZero k] [NeZero K] (G : Geometry k) (D : Plan k K) {c B : ℝ}
    (g : D.Good c B) (hc : c ≤ 1/2) (F : Frames k K) (a : Tag K) (u v : Axes k)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    innerStep (T := Device k K) (boxA G D.O F) (changeRecord
      (effective (invoice G D B a u v γ (chargeRate k B γ))) (boxA G D.O F)) ≤
        burn k B γ • (1 : CMatrix (Port k K)) := by
  refine install_le _ _ _ fun b r i => ?_
  rw [invoice,bill_difference,pairTest,rawTest,bill_test,bill_test,
    smul_comm γ,smul_comm (chargeRate k B γ),← smul_sub]
  refine (smul_le_smul_of_nonneg_left
    (absorb g hc r (angle a i) (angle b i) (u.unit i) (v.unit i) hγ) (sq_nonneg _)).trans ?_
  exact smul_le_of_le_one_left (smul_nonneg (by unfold burn; positivity) zero_le_one)
    (amp_le g.large)


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
