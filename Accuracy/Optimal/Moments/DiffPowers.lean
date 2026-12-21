import Accuracy.Optimal.Moments.GramFlow

/-! # Power rule along a commuting matrix direction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {C : Couple k H} {c₀ e₀ : Bit} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

namespace Tangent
variable {F : ℂ → CMatrix H} {A : CMatrix H}

theorem powers (h : Tangent F A) (hc : Commute A (F 0)) (m : ℕ) :
    Tangent (fun z => F z ^m) ((m:ℂ) • (A * F 0 ^(m-1))) := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_smul]
    exact constant _
  | succ m ih =>
    have ht := ih.mul h
    have he : (m:ℂ) • (A * F 0 ^(m-1)) * F 0 + F 0 ^m * A =
        ((m+1:ℕ):ℂ) • (A * F 0 ^m) := by
      rw [Matrix.smul_mul,Matrix.mul_assoc,← (hc.pow_right m).eq,Nat.cast_add,Nat.cast_one,
        add_smul,one_smul]
      cases m with
      | zero => simp
      | succ d => simp [pow_succ]
    rw [he] at ht
    simp only [pow_succ,Nat.add_sub_cancel]
    exact ht

theorem static (h : Tangent F 0) (m : ℕ) : Tangent (fun z => F z ^ m) 0 := by
  simpa only [Matrix.zero_mul,smul_zero] using h.powers (Commute.zero_left _) m

end Tangent

end QuantumSwitch.Accuracy.Optimal.Moments
