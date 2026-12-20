import Mathlib.MeasureTheory.Group.Circle
import QIT.Symmetry.UnitaryTwirl

/-! # Orthogonality of distinct powers on the unit circle -/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks

def circleLaw : Measure Circle :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure circleLaw := by
  constructor
  simpa [circleLaw] using
    (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle)))

instance : Measure.IsHaarMeasure circleLaw := by
  unfold circleLaw
  infer_instance

theorem odd_rotation {n : ℕ} (hn : 0 < n) :
    ∃ z : Circle, (z : ℂ)^n = -1 := by
  refine ⟨Circle.exp (Real.pi / n), ?_⟩
  rw [Circle.coe_exp,← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  have hh : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  convert Complex.exp_pi_mul_I using 2
  field_simp

theorem mean_power {n : ℕ} (hn : 0 < n) : (∫ z : Circle, (z : ℂ)^n ∂circleLaw) = 0 := by
  obtain ⟨x,hx⟩ := odd_rotation hn
  have hw := integral_mul_left_eq_self (μ := circleLaw) (fun z : Circle => (z : ℂ)^n) x
  simp only [Circle.coe_mul,mul_pow,hx,neg_one_mul,integral_neg] at hw
  exact neg_eq_self.mp hw

theorem power_orthogonal (n m : ℕ) :
    (∫ z : Circle, (z : ℂ)^n * conj ((z : ℂ)^m) ∂circleLaw) = if n = m then 1 else 0 := by
  have he (z : Circle) (k : ℕ) : (z : ℂ)^k * conj ((z : ℂ)^k) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Circle.norm_coe,
      one_pow,one_pow,Complex.ofReal_one]
  rcases lt_trichotomy n m with h|h|h
  · rw [ite_eq_right h.ne]
    have hh (z : Circle) : (z : ℂ)^n * conj ((z : ℂ)^m) = conj ((z : ℂ)^(m-n)) := by
      rw [show (z : ℂ)^m = (z : ℂ)^n * (z : ℂ)^(m-n) by
        rw [← pow_add,Nat.add_sub_of_le h.le],map_mul,← mul_assoc,he,one_mul]
    simp only [hh,integral_conj,mean_power (Nat.sub_pos_of_lt h),map_zero]
  · subst m
    simp only [he]
    simp
  · rw [ite_eq_right h.ne']
    have hh (z : Circle) : (z : ℂ)^n * conj ((z : ℂ)^m) = (z : ℂ)^(n-m) := by
      rw [show (z : ℂ)^n = (z : ℂ)^(n-m) * (z : ℂ)^m by
        rw [← pow_add,Nat.sub_add_cancel h.le],mul_assoc,he,mul_one]
    simp only [hh,mean_power (Nat.sub_pos_of_lt h)]

end QuantumSwitch.Accuracy.Blocks
