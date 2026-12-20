import QuantumSwitch.Stinespring.Programming.PartialSwap
import QuantumSwitch.Stinespring.Programming.Rotation
import QuantumSwitch.Channels.Hybrid

/-!
# The one-sample error bound

Subtraction of the ideal projector rotation from the partial swap gives
the three terms of Eq. (residual) in S3. The replacement preserves the
entire reference marginal. Applying the trace-norm estimates to a joint
state gives half-diamond error at most 2 h².
-/

namespace QuantumSwitch.DME

open QIT Matrix Real Wires

noncomputable section

variable {H R : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

theorem replacement_reference (σ : State H) (X : CMatrix (H × R)) :
    ((replace σ).prod (Channel.idChannel R)).map X =
      Matrix.kronecker σ.matrix (partialTraceA X) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [prod_id_entry, replace_map]
  exact mul_comm _ _

omit [DecidableEq H] in
theorem commutator_smul (a : ℂ) (P X : CMatrix H) :
    commutator (a • P) X = a • commutator P X := by
  rw [commutator, commutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

omit [Fintype H] [DecidableEq H] [Fintype R] in
theorem keep_smul (a : ℂ) (P : CMatrix H) : keep R (a • P) = a • keep R P :=
  Matrix.smul_kronecker _ _ _

omit [DecidableEq H] in
private theorem action_residual (P X Y : CMatrix H) (a h : ℝ) :
    (((cos h ^ 2 : ℝ) : ℂ) • X + ((sin h ^ 2 : ℝ) : ℂ) • Y -
       (Complex.I * (sin h * cos h : ℝ)) • commutator ((a : ℂ) • P) X) -
      (X - (Complex.I * sin (h*a)) • commutator P X -
        ((1 - cos (h*a) : ℝ) : ℂ) • commutator P (commutator P X)) =
        residual P X Y a h := by
  rw [commutator_smul, Real.cos_sq', residual, mismatch, Real.sin_two_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- The residual identity is linear and holds on arbitrary operators. -/
theorem residual_eq (σ : State H) {P : CMatrix H} (hp : IsStarProjection P) {a : ℝ}
    (hσ : σ.matrix = (a : ℂ) • P) (h : ℝ) (X : CMatrix (H × R)) :
    ((step σ h).prod (Channel.idChannel R)).map X -
      ((ideal P hp (h*a)).prod (Channel.idChannel R)).map X =
      residual (keep R P) X (((replace σ).prod (Channel.idChannel R)).map X) a h := by
  rw [step_reference, ideal_reference, hσ, keep_smul, action_residual]

theorem step_error (σ : State H) {P : CMatrix H} (hp : IsStarProjection P) {a h : ℝ}
    (hσ : σ.matrix = (a : ℂ) • P) (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) :
    CompleteBound (step σ h) (ideal P hp (h*a)) (2 * h^2) := by
  intro R _ _ ρ
  let τ := ((replace σ).prod (Channel.idChannel R)).applyState ρ
  change (1/2 : ℝ) * traceNorm
    (((step σ h).prod (Channel.idChannel R)).map ρ.matrix -
      ((ideal P hp (h*a)).prod (Channel.idChannel R)).map ρ.matrix) ≤ 2 * h^2
  rw [residual_eq σ hp hσ]
  have hb := residual_trace_bound (keep_projection R hp) ρ τ ha ha' hh
  change (1/2 : ℝ) * traceNorm (residual (keep R P) ρ.matrix τ.matrix a h) ≤ _
  linarith

end

end QuantumSwitch.DME
