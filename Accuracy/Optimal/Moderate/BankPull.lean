import Accuracy.Optimal.Moderate.BankValue

/-! # Supermartingale step with two independent thresholds -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

open Gaussian

variable {k n : ℕ} [NeZero k] {w : Fin k → ℂ}

namespace Thresholds

variable (R : Thresholds k)

def height (d : Bit) := if d = 0 then R.first else R.second

def value (d : Bit) (z : Config k) (w : Fin k → ℂ) :=
  z.1.value R.first (decide (d = 0)) w ⊗ₖ z.2.value R.second (decide (d = 1)) w

omit [NeZero k] in
theorem value_pos (d : Bit) (z : Config k) (hw : lengthSq w ≤ 1) :
    0 ≤ R.value d z w :=
  ((z.1.value_pos _ _ hw).posSemidef.kronecker (z.2.value_pos _ _ hw).posSemidef).nonneg

theorem value_le (d : Bit) (z : Config k) (hw : lengthSq w ≤ 1) :
    R.support z ≤ R.value d z w :=
  (kron_left_mono (z.1.value_le R.hfirst _ hw) (z.2.guard_proj _).nonneg).trans
    (right_mono (z.1.value_pos _ _ hw) (z.2.value_le R.hsecond _ hw))

omit [NeZero k] in
theorem value_initial (d : Bit) (hw : lengthSq w ≤ 1) :
    R.value d (Bank.initial k,Bank.initial k) w ≤
      Real.exp (6 * (1/4) * R.height d) • 1 := by
  let z := Bank.initial k
  have h (a : ℕ) : z.value a true w ≤ Real.exp (6 * (1/4) * a) • (1 : CMatrix z.Mem) :=
    liveValue_empty a z.proj hw (by norm_num)
  have e (a : ℕ) : z.value a false w = 1 := Bank.guard_initial k a
  fin_cases d
  · change z.value R.first true w ⊗ₖ z.value R.second false w ≤
      Real.exp (6 * (1/4) * R.first) • 1
    rw [e]
    refine le_trans (kron_left_mono (h _) zero_le_one) ?_
    rw [smul_kronecker,one_kronecker_one]
  · change z.value R.first false w ⊗ₖ z.value R.second true w ≤
      Real.exp (6 * (1/4) * R.second) • 1
    rw [e]
    refine le_trans (right_mono zero_le_one (h _)) ?_
    rw [kronecker_smul,one_kronecker_one]

theorem pull_value (d : Bit) (z : Config k) (j : Job) (hw : lengthSq w ≤ 1) :
    ∑ r : R.Outcome z j, (R.op z j r)ᴴ *
      ((if R.mark .pass d z j r then boost w (1/8) else 1) ⊗ₖ R.value d (R.after z j r) w) *
        R.op z j r ≤ (1 : CMatrix (Fin k)) ⊗ₖ R.value d z w := by
  let a := decide (d = 0)
  let b := decide (d = 1)
  cases j with
  | first =>
    change ∑ e : z.1.Event R.first, (leftPart (z.1.op e) (z.2.guard R.second))ᴴ *
      ((if a && e.isTest then boost w (1/8) else 1) ⊗ₖ
        ((z.1.after e).value R.first a w ⊗ₖ z.2.value R.second b w)) *
          leftPart (z.1.op e) (z.2.guard R.second) ≤ _
    simp only [← leftPart_kron,leftPart_adjoint,leftPart_mul,z.2.guard_value,leftPart_sum]
    rw [value,← leftPart_kron]
    exact leftPart_mono (z.1.pull_value R.hfirst a hw) (z.2.value_pos R.second b hw)
  | second =>
    change ∑ e : z.2.Event R.second, (rightPart (z.2.op e) (z.1.guard R.first))ᴴ *
      ((if b && e.isTest then boost w (1/8) else 1) ⊗ₖ
        (z.1.value R.first a w ⊗ₖ (z.2.after e).value R.second b w)) *
          rightPart (z.2.op e) (z.1.guard R.first) ≤ _
    simp only [← rightPart_kron,rightPart_adjoint,rightPart_mul,z.1.guard_value,rightPart_sum]
    rw [value,← rightPart_kron]
    exact rightPart_mono (z.2.pull_value R.hsecond b hw) (z.1.value_pos R.first a hw)
  | idle =>
    let L := (1 : CMatrix (Fin k)) ⊗ₖ R.support z
    change (∑ _ : Unit, Lᴴ * ((1 : CMatrix (Fin k)) ⊗ₖ R.value d z w) * L) ≤ _
    simp only [Fintype.sum_unique,L,support,value,conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,z.1.guard_value,
      z.2.guard_value,le_refl]

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
