import Accuracy.Optimal.Shared.Calibration.ResolventGap

/-! # Regularized reconstruction maps and their increments -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {c : ℝ} {P Q : Cuts k n} {Ω : Set (Orient (Pair k) n)}

def response (P : Cuts k n) (a d : Fin n) (p : Orient (Pair k) n) :=
  mask P a * (p a).val * resolvent p P * (p d).valᴴ

def increment (P Q : Cuts k n) (a d : Fin n) (p : Orient (Pair k) n) :=
  response P a d p - response Q a d p

theorem response_fixed (hP : Admissible c P) (a d : Fin n) (p : Orient (Pair k) n) :
    mask P a * response P a d p = response P a d p := by
  unfold response
  simp only [← Matrix.mul_assoc,(hP.proj a).isIdempotentElem.eq]

theorem increment_eq (P Q : Cuts k n) (a d : Fin n) (p : Orient (Pair k) n) :
    increment P Q a d p =
      (mask P a-mask Q a)*(p a).val*resolvent p P*(p d).valᴴ +
      mask Q a*(p a).val*(resolvent p P-resolvent p Q)*(p d).valᴴ := by
  simp only [increment,response,Matrix.sub_mul,Matrix.mul_sub]
  abel

variable [NeZero k] [NeZero n]

omit [NeZero n] in
theorem response_continuous (hP : Admissible c P) (a d : Fin n) :
    Continuous (response P a d) := by
  have h := resolvent_continuous hP
  unfold response
  fun_prop

omit [NeZero n] in
theorem response_integrable (hP : Admissible c P) (a d : Fin n) :
    Integrable (response P a d) (draws (Pair k) n) :=
  (response_continuous hP _ _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [NeZero n] in
theorem response_le (hP : Admissible c P) (a d : Fin n) (p : Orient (Pair k) n) :
    ‖response P a d p‖ ≤ ‖resolvent p P‖ :=
  (op_contract_right (adjoint_contract (rotation_norm _)) _).trans
    (op_contract_left ((op_contract_right (rotation_norm _) _).trans
      (projection_norm (hP.proj a))) _)

theorem increment_le (hP : Admissible c P) (hQ : Admissible c Q)
    (a d : Fin n) (p : Orient (Pair k) n) :
    ‖increment P Q a d p‖ ≤ 4*k^2*‖P-Q‖ := by
  rw [increment_eq]
  have hr := adjoint_contract (rotation_norm (p d))
  refine (norm_add_le _ _).trans ((add_le_add
    ((op_contract_right hr _).trans ((norm_mul_le _ _).trans
      (mul_le_mul ((op_contract_right (rotation_norm _) _).trans (mask_gap hP hQ a))
        (resolvent_norm p hP) (norm_nonneg _) (by positivity))))
    ((op_contract_right hr _).trans ((op_contract_left ((op_contract_right
      (rotation_norm _) _).trans (projection_norm (hQ.proj a))) _).trans
      (resolvent_gap p hP hQ)))).trans ?_)
  have h : (k:ℝ) ≤ (k:ℝ)^2 := le_self_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ k)) (by decide)
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (P-Q))]

theorem response_control (hΩ : ∀ p ∈ Ω, Robust c p) (hP : Admissible c P)
    (a d : Fin n) : Control Ω (response P a d) 64 :=
  (((Control.constant (projection_norm (hP.proj a))).mul (Control.rotation a)).mul
    (Control.res hΩ hP) |>.mul (Control.rotation d).adjoint).mono (by norm_num)

theorem increment_control (hΩ : ∀ p ∈ Ω, Robust c p) (hP : Admissible c P)
    (hQ : Admissible c Q) (a d : Fin n) :
    Control Ω (increment P Q a d) (8320*‖P-Q‖) := by
  have h₁ := ((Control.constant (Ω:=Ω) (mask_gap hP hQ a)).mul (Control.rotation a)).mul
    (Control.res hΩ hP) |>.mul (Control.rotation d).adjoint
  have h₂ := ((Control.constant (Ω:=Ω) (projection_norm (hQ.proj a))).mul
    (Control.rotation a)).mul (Control.res_delta hΩ hP hQ) |>.mul (Control.rotation d).adjoint
  rw [show increment P Q a d = _ from funext (increment_eq P Q a d)]
  exact (h₁.add h₂).mono (le_of_eq (by ring))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
