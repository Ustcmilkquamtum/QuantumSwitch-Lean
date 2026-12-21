import Accuracy.Optimal.Precision.PanelPositive

/-! # A row estimate for a finite family of slot insertions -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable {X : Type} [Fintype X] {A : ℝ}

theorem orthogonal_test {Q : CMatrix X} (hQ : IsStarProjection Q)
    (v : X → ℂ) : (overlap (Q *ᵥ v) v).re = weight (Q *ᵥ v) := by
  have h := adjoint_pair Q (Q *ᵥ v) v
  rw [show Qᴴ = Q from hQ.isSelfAdjoint,Matrix.mulVec_mulVec,hQ.isIdempotentElem.eq,
    overlap_self] at h
  rw [← h,Complex.ofReal_re]

theorem row {I : Finset (Fin q)} (J : Fin q → Fin k → CMatrix X)
    (Q : CMatrix X) (hQ : IsStarProjection Q)
    (v : Fin k → X → ℂ) (u : Fin q → X → ℂ)
    (hv : ∀ x, v x = ∑ s ∈ I, J s x *ᵥ u s) (ha : 0 < A)
    (hb : ∀ f : Fin k → X → ℂ, (∀ x, Q *ᵥ f x = f x) →
        (∑ s ∈ I, weight (∑ x, (J s x)ᴴ *ᵥ f x)) ≤ A * ∑ x, weight (f x)) :
    (∑ x, weight (Q *ᵥ v x)) ≤ A * ∑ s ∈ I, weight (u s) := by
  let w x := Q *ᵥ v x
  let g s := ∑ x, (J s x)ᴴ *ᵥ w x
  have he : (∑ x, weight (w x)) = ∑ s ∈ I, (overlap (g s) (u s)).re := by
    conv =>
      lhs
      arg 2
      ext x
      rw [show weight (w x) = (overlap (w x) (v x)).re from (orthogonal_test hQ _).symm,
        hv x,overlap_sum_right,Complex.re_sum]
    rw [Finset.sum_comm]
    simp only [g,overlap_sum_left,Complex.re_sum,adjoint_pair]
  have hh : (∑ s ∈ I, weight (g s)) ≤ A * ∑ x, weight (w x) := by
    exact hb w fun x => by unfold w; rw [Matrix.mulVec_mulVec,hQ.isIdempotentElem.eq]
  have hs (s : Fin q) :
      2 * A * (overlap (g s) (u s)).re ≤ weight (g s) + A^2 * weight (u s) := by
    have h := overlap_re_le (g s) ((A:ℂ) • u s)
    rw [overlap_smul_right,Complex.re_ofReal_mul,weight_scale,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ha] at h
    linarith
  have h := Finset.sum_le_sum (fun s (_ : s ∈ I) => hs s)
  rw [← Finset.mul_sum,← he,Finset.sum_add_distrib,← Finset.mul_sum] at h
  exact (mul_le_mul_iff_right₀ ha).mp (by change A * (∑ x, weight (w x)) ≤ _; linarith)

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
