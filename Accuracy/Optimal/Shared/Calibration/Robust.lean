import Accuracy.Optimal.Shared.Calibration.Average
import Accuracy.Optimal.Shared.Calibration.Loss

/-! # A common lower bound on every transported product frame -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {c δ : ℝ} {P : Cuts k n} {p : Orient (Pair k) n}

theorem Admissible.mono {c' : ℝ} (h : Admissible c P) (hc : c ≤ c') :
    Admissible c' P := by
  have hm (X : CMatrix (Fin k)) (hx : FactorCut X c) : FactorCut X c' :=
    ⟨hx.adjoint,hx.square,hx.loss.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  exact ⟨fun i => hm _ (h.1 i),fun i => hm _ (h.2 i)⟩

def Robust (c : ℝ) (p : Orient (Pair k) n) : Prop :=
  ∀ P : Cuts k n, Admissible c P → ‖1-frame p (mask P)‖ ≤ 1/4

theorem Robust.mono {c' : ℝ} (h : Robust c p) (hc : c' ≤ c) : Robust c' p :=
  fun P hp => h P (hp.mono hc)

variable [NeZero k] [NeZero n]

theorem robust (hn : 8 ≤ n) (hd : 0 ≤ δ) (hs : n^2*(4*δ) ≤ 2)
    (h : SpreadOut ⌊c*k⌋₊ δ p) : Robust c p := by
  intro P hP
  let A := fun i => back (p i) (1-mask P i)
  have hp (i) : IsStarProjection (A i) := back_projection _ (hP.proj i).one_sub
  have ha (i j) (hi : i ≠ j) : ‖A i * A j‖ ≤ 4*δ := by
    unfold A
    rw [back_mul]
    exact (op_contract_right (rotation_norm _) _).trans
      ((op_contract_left (adjoint_contract (rotation_norm _)) _).trans
        (loss_bound hP i j (h i j hi)))
  rw [← frame_one p,← frame_sub]
  change ‖avg A‖ ≤ _
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sum_projection_norm hp (by positivity) hs ha)
    (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  linarith

omit [NeZero k] [NeZero n] in
theorem frame_nonnegative (p : Orient (Pair k) n) (hP : Admissible c P) :
    0 ≤ frame p (mask P) := by
  refine smul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) (Finset.sum_nonneg fun i _ => ?_)
  have hp := back_projection (p i) (hP.proj i)
  have h := (Matrix.posSemidef_conjTranspose_mul_self (back (p i) (mask P i))).nonneg
  rwa [show (back (p i) (mask P i))ᴴ = _ from hp.isSelfAdjoint,hp.isIdempotentElem.eq] at h

theorem frame_compl (p : Orient (Pair k) n) (hP : Admissible c P) :
    ‖1-frame p (mask P)‖ ≤ 1 := by
  rw [← frame_one p,← frame_sub]
  exact frame_norm _ _ fun i => projection_norm (hP.proj i).one_sub

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
