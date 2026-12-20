import Accuracy.Blocks.Quiet

/-! # Tests against the two rows orthogonal to the ideal support -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {J : Type} [Fintype J] {W : J → Register} {m : J → ℕ}
  {ε : ℝ} {z : ℂ} {X : View Q Q W m}

def Tested (X : View Q Q W m) (z : ℂ) (ε : ℝ) :=
  ∀ E, Good E → (E * view X).trace.re ≤ (E * bare (survival z) (decay z)).trace.re + ε

theorem scaled_good (R : Probe) {c : ℝ} (hc : 0 < c)
    (h : R * Rᴴ = (c : ℂ) • (1 : CMatrix Unit)) : Good ((c : ℂ)⁻¹ • (Rᴴ * R)) := by
  apply good_projection
  · simp [Matrix.conjTranspose_mul]
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc R Rᴴ,
      h,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,inv_smul_smul₀
      (Complex.ofReal_ne_zero.mpr hc.ne')]

theorem Tested.test (h : Tested X z ε) (R : Probe) {c : ℝ} (hc : 0 < c)
    (hn : R * Rᴴ = (c : ℂ) • (1 : CMatrix Unit))
    (hu : R * bare (survival z) (decay z) = 0) :
    (Rᴴ * R * view X).trace.re ≤ c * ε := by
  have hw := h _ (scaled_good R hc hn)
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc Rᴴ R (bare _ _),hu,
    Matrix.mul_zero,smul_zero,Matrix.trace_zero,Complex.zero_re,zero_add,
    Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hw
  exact (inv_mul_le_iff₀ hc).mp hw

theorem test_quiet (R : Probe) (X : View Q Q W m) :
    mass (R * rows X) ≤ (Rᴴ * R * view X).trace.re := by
  rw [mass,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,Matrix.mul_assoc (Rᴴ * R),Matrix.trace_mul_comm,
    Matrix.trace_mul_comm (Rᴴ * R)]
  exact pair_mono (rows_le X) (posSemidef_conjTranspose_mul_self _).nonneg

theorem Tested.quiet (h : Tested X z ε) (hz : ‖z‖ ≤ 1) :
    mass (entry (0,1) * rows X) ≤ ε ∧
    mass (entry (1,1) * rows X - z • (entry (0,0) * rows X)) ≤ (1+‖z‖^2) * ε := by
  have h₀ := h.test (entry (0,1)) (c := 1) (by norm_num)
    (by rw [entry_norm,Complex.ofReal_one,one_smul]) (support hz).1
  have h₁ := (test_quiet _ _).trans
    (h.test (forbidden z) (by positivity) (forbidden_norm z) (support hz).2)
  rw [one_mul] at h₀
  rw [forbidden,Matrix.sub_mul,Matrix.smul_mul] at h₁
  exact ⟨(test_quiet _ _).trans h₀,h₁⟩

end QuantumSwitch.Accuracy.Blocks
