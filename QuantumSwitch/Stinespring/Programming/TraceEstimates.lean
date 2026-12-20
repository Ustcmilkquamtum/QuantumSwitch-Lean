import QuantumSwitch.Stinespring.Programming.Accuracy
import QIT.Channels.Diamond

/-!
# Trace-norm estimates for the partial-swap residual

Centering a projection gives a self-adjoint unitary after multiplication
by two. The commutator bound below therefore has constant one. It holds
for arbitrary matrices, including those on a system enlarged by a reference.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real

noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

theorem traceNorm_sub_le (X Y : CMatrix H) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  simpa only [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le X (-Y)

theorem traceNorm_smul_le (z : ℂ) (X : CMatrix H) :
    traceNorm (z • X) ≤ ‖z‖ * traceNorm X := by
  obtain ⟨U,hU⟩ := traceNorm_variational_exists_unitary_abs_trace (z • X)
  rw [← hU, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change ‖z * (X * U.val).trace‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (traceNorm_variational_unitary_abs_trace_le X U)
    (norm_nonneg _)

theorem traceNorm_state (ρ : State H) : traceNorm ρ.matrix = 1 := by
  rw [traceNorm_posSemidef_eq_trace_re _ ρ.pos, ρ.trace_eq_one, Complex.one_re]

theorem traceNorm_unitary_mul (U X : CMatrix H) (h : Uᴴ * U = 1) :
    traceNorm (U * X) = traceNorm X := by
  apply traceNorm_eq_of_conjTranspose_mul_eq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul]

theorem traceNorm_mul_unitary (X U : CMatrix H) (h : U * Uᴴ = 1) :
    traceNorm (X * U) = traceNorm X := by
  apply traceNorm_eq_of_mul_conjTranspose_eq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, h, Matrix.one_mul]

def commutator (P X : CMatrix H) : CMatrix H := P * X - X * P

theorem commutator_bound {P : CMatrix H} (hp : IsStarProjection P) (X : CMatrix H) :
    traceNorm (commutator P X) ≤ traceNorm X := by
  let U := 2 * P - 1
  have hu : U ∈ unitary (CMatrix H) := hp.two_mul_sub_one_mem_unitary
  have h₂ : ((2 : ℝ) : ℂ) • commutator P X = U * X - X * U := by
    simp only [U, commutator, Complex.ofReal_ofNat, two_smul ℂ, two_mul, sub_mul, mul_sub,
      add_mul, mul_add, one_mul, mul_one]
    abel
  have h := traceNorm_sub_le (U * X) (X * U)
  rw [← h₂, traceNorm_real_smul_eq (by norm_num : (0:ℝ) ≤ 2),
    traceNorm_unitary_mul _ _ hu.1, traceNorm_mul_unitary _ _ hu.2] at h
  linarith

theorem double_commutator_bound {P : CMatrix H} (hp : IsStarProjection P) (X : CMatrix H) :
    traceNorm (commutator P (commutator P X)) ≤ traceNorm X :=
  (commutator_bound hp _).trans (commutator_bound hp X)

/-- The exact residual, with the replacement output written separately. -/
def residual (P X Y : CMatrix H) (a h : ℝ) : CMatrix H :=
  ((sin h ^ 2 : ℝ) : ℂ) • (Y - X) +
    (Complex.I * (mismatch a h : ℂ)) • commutator P X +
    ((1 - cos (h * a) : ℝ) : ℂ) • commutator P (commutator P X)

theorem residual_trace_bound {P : CMatrix H} (hp : IsStarProjection P)
    (ρ τ : State H) {a h : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) :
    traceNorm (residual P ρ.matrix τ.matrix a h) ≤ 4 * h^2 := by
  have h₁ : traceNorm (((sin h ^ 2 : ℝ) : ℂ) • (τ.matrix - ρ.matrix)) ≤ sin h ^ 2 * 2 := by
    rw [traceNorm_real_smul_eq (sq_nonneg (sin h))]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h := traceNorm_sub_le τ.matrix ρ.matrix
    rw [traceNorm_state, traceNorm_state] at h
    linarith
  have h₂ : traceNorm ((Complex.I * (mismatch a h : ℂ)) • commutator P ρ.matrix) ≤
      |mismatch a h| := by
    refine (traceNorm_smul_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((commutator_bound hp _).trans_eq (traceNorm_state _))
  have h₃ : traceNorm (((1 - cos (h * a) : ℝ) : ℂ) •
      commutator P (commutator P ρ.matrix)) ≤ 1 - cos (h * a) := by
    have hc := sub_nonneg.mpr (Real.cos_le_one (h * a))
    rw [traceNorm_real_smul_eq hc]
    exact mul_le_of_le_one_right hc
      ((double_commutator_bound hp _).trans_eq (traceNorm_state _))
  apply le_trans _ (residual_bound ha ha' hh)
  unfold residual
  exact (traceNorm_add_le _ _).trans
    (add_le_add ((traceNorm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

end

end QuantumSwitch.DME
