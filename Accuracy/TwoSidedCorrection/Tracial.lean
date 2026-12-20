import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Elementary weighted trace inequalities for (90)–(91)

We use the pre-inner product induced by a positive sender matrix, allowing
singular marginals. The estimates are additive versions of Hölder's
inequality, convenient for summing over blocks without fractional powers.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {σ : Type*} [Fintype σ]

def tau (ρ A : Matrix σ σ ℂ) : ℂ := (ρ * A).trace

def second (ρ A : Matrix σ σ ℂ) : ℝ := (tau ρ (A * Aᴴ)).re

def fourth (ρ A : Matrix σ σ ℂ) : ℝ := second ρ (A * Aᴴ)

theorem tau_sum {ι : Type*} [Fintype ι] (ρ : Matrix σ σ ℂ) (A : ι → Matrix σ σ ℂ) :
    tau ρ (∑ i, A i) = ∑ i, tau ρ (A i) := by
  simp only [tau, Matrix.mul_sum, Matrix.trace_sum]

theorem tau_cycle {ρ A : Matrix σ σ ℂ} (ha : Commute ρ A) (B : Matrix σ σ ℂ) :
    tau ρ (A * B) = tau ρ (B * A) := by
  rw [tau, tau, ← Matrix.mul_assoc, ha.eq, Matrix.mul_assoc, Matrix.trace_mul_comm A,
    Matrix.mul_assoc]

theorem tau_adjoint {ρ : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (A : Matrix σ σ ℂ) :
    tau ρ Aᴴ = star (tau ρ A) := by
  rw [tau, tau, ← trace_conjTranspose, conjTranspose_mul, hρ.isHermitian.eq,
    trace_mul_comm]

theorem commute_adjoint {ρ A : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (ha : Commute ρ A) :
    Commute ρ Aᴴ := by
  show ρ * Aᴴ = Aᴴ * ρ
  simpa only [conjTranspose_mul, hρ.isHermitian.eq] using
    congrArg Matrix.conjTranspose ha.eq.symm

theorem tau_nonneg {ρ : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (A : Matrix σ σ ℂ) :
    0 ≤ (tau ρ (Aᴴ * A)).re := by
  rw [tau, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same A).trace_nonneg).1

theorem second_nonneg {ρ : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (A : Matrix σ σ ℂ) :
    0 ≤ second ρ A := by
  simpa only [second, conjTranspose_conjTranspose] using tau_nonneg hρ Aᴴ

theorem fourth_nonneg {ρ : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (A : Matrix σ σ ℂ) :
    0 ≤ fourth ρ A :=
  second_nonneg hρ _

theorem cross_nonneg {ρ A : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (ha : Commute ρ A)
    (B : Matrix σ σ ℂ) : 0 ≤ (tau ρ (A * Aᴴ * (B * Bᴴ))).re := by
  rw [Matrix.mul_assoc A, tau_cycle ha]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
    tau_nonneg hρ (Bᴴ * A)

/-- Cauchy–Schwarz followed by 2xy ≤ x² + y² in the weighted seminorm.
The inner product is the one supplied by Mathlib's matrix order library. -/
theorem tau_bound {ρ : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (X Y : Matrix σ σ ℂ) :
    2 * ‖tau ρ (Xᴴ * Y)‖ ≤ (tau ρ (Xᴴ * X)).re + (tau ρ (Yᴴ * Y)).re := by
  let _ := ρ.toMatrixSeminormedAddCommGroup hρ
  let _ := ρ.toMatrixInnerProductSpace hρ
  have hip (A B : Matrix σ σ ℂ) : ⟪A, B⟫_ℂ = tau ρ (Aᴴ * B) := by
    change (B * ρ * Aᴴ).trace = (ρ * (Aᴴ * B)).trace
    rw [Matrix.mul_assoc, trace_mul_comm B, Matrix.mul_assoc]
  have hs (A : Matrix σ σ ℂ) : (tau ρ (Aᴴ * A)).re = ‖A‖ ^ 2 := by
    rw [← hip]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) A
  rw [hs, hs, ← hip]
  nlinarith only [norm_inner_le_norm (𝕜 := ℂ) X Y, sq_nonneg (‖X‖ - ‖Y‖)]

/-- Bound the triple product while leaving the outside pair together.
This is used for the transposition contractions. -/
theorem triple_bound {ρ A : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (ha : Commute ρ A)
    (B C : Matrix σ σ ℂ) :
    2 * ‖tau ρ (A * B * C)‖ ≤ second ρ B + (tau ρ (Cᴴ * C * (A * Aᴴ))).re := by
  have h := tau_bound hρ Bᴴ (C * A)
  rw [conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc Aᴴ,
    tau_cycle (commute_adjoint hρ ha)] at h
  rw [Matrix.mul_assoc A, tau_cycle ha]
  simpa only [second, Matrix.mul_assoc] using h

/-- A four-factor estimate with unit total weight. It yields a uniform
bound on individual tensor entries and on the reverse 3-cycle. -/
theorem triple_bound_fourth {ρ A : Matrix σ σ ℂ} (hρ : ρ.PosSemidef) (ha : Commute ρ A)
    (B C : Matrix σ σ ℂ) :
    4 * ‖tau ρ (A * B * C)‖ ≤ 2 * second ρ B + fourth ρ Cᴴ + fourth ρ A := by
  have h := tau_bound hρ (Cᴴ * C) (A * Aᴴ)
  have h' := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two).trans h
  simp only [fourth, second, conjTranspose_mul, conjTranspose_conjTranspose] at h' ⊢
  have h₀ := triple_bound hρ ha B C
  unfold second at h₀
  linarith only [h', h₀]

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
