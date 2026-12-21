import Accuracy.Optimal.Moderate.BankTests
import Accuracy.Optimal.Shared.RowTail
import Accuracy.Optimal.Shared.ValueBound

/-! # Directional estimates on a single retiring memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

open Gaussian

variable {k n : ℕ} [NeZero k] {w : Fin k → ℂ}

theorem right_mono {T U : Type} [Fintype T] [Fintype U]
    {A : CMatrix T} {M N : CMatrix U} (ha : 0 ≤ A) (h : M ≤ N) :
    A ⊗ₖ M ≤ A ⊗ₖ N := by
  have ht : A ⊗ₖ N - A ⊗ₖ M = A ⊗ₖ (N - M) := by
    ext
    simp [Matrix.kroneckerMap_apply,mul_sub]
  rw [Matrix.le_iff,ht]
  exact ha.posSemidef.kronecker (Matrix.le_iff.mp h)

namespace Bank

variable (z : Bank k) {R : ℕ}

def value (R : ℕ) (b : Bool) (w : Fin k → ℂ) :=
  if b then liveValue z.len R z.Q w (1/4) else z.guard R

omit [NeZero k] in
theorem value_pos (R : ℕ) (b : Bool) (hw : lengthSq w ≤ 1) : 0 ≤ z.value R b w := by
  cases b
  · exact (z.guard_proj _).nonneg
  · exact liveValue_nonneg _ _ z.proj hw (by norm_num) le_rfl

theorem value_le (hR : k ≤ R) (b : Bool) (hw : lengthSq w ≤ 1) :
    z.guard R ≤ z.value R b w := by
  cases b
  · exact le_rfl
  · exact retained_le_liveValue _ ((NeZero.pos _).trans_le hR) z.proj hw (by norm_num) le_rfl

omit [NeZero k] in
theorem guard_value (R : ℕ) (b : Bool) (w : Fin k → ℂ) :
    (z.guard R)ᴴ * z.value R b w * z.guard R = z.value R b w := by
  have hp := z.guard_proj R
  rw [show (z.guard R)ᴴ = _ from hp.isSelfAdjoint]
  cases b
  · simp only [value,Bool.false_eq_true,ite_false,hp.isIdempotentElem.eq]
  · exact liveValue_active _ _ z.proj _ _

theorem pull_value (hR : k ≤ R) (b : Bool) (hw : lengthSq w ≤ 1) :
    ∑ e : z.Event R, (z.op e)ᴴ *
      ((if b && e.isTest then boost w (1/8) else 1) ⊗ₖ (z.after e).value R b w) * z.op e ≤
      (1 : CMatrix (Fin k)) ⊗ₖ z.value R b w := by
  cases b
  · change ∑ e : z.Event R, (z.op e)ᴴ *
      ((1 : CMatrix (Fin k)) ⊗ₖ (z.after e).guard R) * z.op e ≤
      (1 : CMatrix (Fin k)) ⊗ₖ z.guard R
    simp only [Matrix.mul_assoc,z.compatible hR,z.complete hR,le_refl]
  · exact (z.rule R).route_bound (ph := 1/2) (pa := 1/2) z.proj (by simpa using hR)
      (by norm_num) (by norm_num) (by norm_num) 0 hw (by norm_num) le_rfl equal_split_gain

end Bank

end QuantumSwitch.Accuracy.Optimal.Moderate
