import Accuracy.Optimal.Shared.Calibration.Control

/-! # Frame inverse identities with a small difference factor -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} [NeZero k] [NeZero n] {c : ℝ} {P Q : Cuts k n}
  {Ω : Set (Orient (Pair k) n)}

omit [NeZero n] in
theorem resolvent_sub (p q : Orient (Pair k) n)
    (hP : Admissible c P) (hQ : Admissible c Q) :
    resolvent p P - resolvent q Q =
    resolvent p P * (Calibration.frame q (mask Q) - Calibration.frame p (mask P)) * resolvent q Q := by
  rw [resolvent,resolvent,inverse_diff (regular_unit p hP) (regular_unit q hQ),
    regular,regular,add_sub_add_right_eq_sub]

theorem resolvent_gap (p : Orient (Pair k) n) (hP : Admissible c P) (hQ : Admissible c Q) :
    ‖resolvent p P - resolvent p Q‖ ≤ 2*k^2 * ‖P-Q‖ := by
  have h : ‖Calibration.frame p (mask Q) - Calibration.frame p (mask P)‖ ≤ 2 * ‖P-Q‖ := by
    rw [norm_sub_rev,← frame_sub]
    exact frame_norm _ _ (mask_gap hP hQ)
  rw [resolvent_sub p p hP hQ]
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (resolvent_norm p hP) h (norm_nonneg _) (by positivity)))
    (resolvent_norm p hQ) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem Control.res (hΩ : ∀ p ∈ Ω, Robust c p) (hP : Admissible c P) :
    Control Ω (fun p => resolvent p P) 8 := by
  refine ⟨by norm_num,fun p hp => (resolvent_small (hΩ p hp) hP).trans (by norm_num),?_⟩
  intro p hp q hq
  have h : hs (Calibration.frame q (mask P) - Calibration.frame p (mask P)) ≤ 2*1*gap p q := by
    rw [hs_sub,dist_comm,← hs_sub]
    exact frame_gap p q _ zero_le_one (fun a => projection_norm (hP.proj a))
  rw [resolvent_sub p q hP hP]
  refine (hs_mul_right _ _).trans ((mul_le_mul
    ((hs_mul_left _ _).trans (mul_le_mul (resolvent_small (hΩ p hp) hP) h
      (hs_nonneg _) (by norm_num))) (resolvent_small (hΩ q hq) hP)
      (norm_nonneg _) (by have : 0 ≤ gap p q := dist_nonneg; positivity)).trans_eq ?_)
  ring

theorem Control.res_delta (hΩ : ∀ p ∈ Ω, Robust c p) (hP : Admissible c P)
    (hQ : Admissible c Q) :
    Control Ω (fun p => resolvent p P - resolvent p Q) (1024 * ‖P-Q‖) := by
  have h : Control Ω (fun p => Calibration.frame p (mask Q) - Calibration.frame p (mask P)) (2*(2*‖P-Q‖)) := by
    simp_rw [← frame_sub]
    apply Control.frame (by positivity)
    intro a
    rw [norm_sub_rev]
    exact mask_gap hP hQ a
  simp_rw [resolvent_sub _ _ hP hQ]
  refine (((Control.res hΩ hP).mul h).mul (Control.res hΩ hQ)).mono ?_
  exact le_of_eq (by ring)

omit [NeZero n] in
theorem resolvent_exact {p : Orient (Pair k) n} (h : Robust c p) (hP : Admissible c P) :
    ‖(Calibration.frame p (mask P))⁻¹ - resolvent p P‖ ≤ 4*(k:ℝ)⁻¹ := by
  rw [resolvent,inverse_diff (frame_unit h hP) (regular_unit _ hP),
    show regular p P - Calibration.frame p (mask P) = (k:ℝ)⁻¹ • 1 from add_sub_cancel_left _ _]
  have he : ‖(k:ℝ)⁻¹ • (1 : CMatrix (Pair k))‖ = (k:ℝ)⁻¹ := by
    rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (frame_inverse h hP) he.le
      (norm_nonneg _) (by norm_num))) (resolvent_small h hP)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
