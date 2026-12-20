import QuantumSwitch.Gaussian.Density
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact monomial moments of a single circular Gaussian -/

open MeasureTheory Real
open scoped ComplexConjugate Nat
noncomputable section
namespace QuantumSwitch.Gaussian

theorem norm_moment (n : ℕ) :
    (∫ z, ‖z‖^(2*n) ∂standardOne) = (n.factorial : ℝ) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (by norm_num : (1 : ℝ) ≤ 2)
    (show -2 < ((2*n : ℕ) : ℝ) from lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (by positivity))
  rw [show (((2*n : ℕ) : ℝ) + 2) / 2 = n + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast,Real.rpow_two] at h
  rw [one_integral]
  have he (z : ℂ) : pdf z • ‖z‖^(2*n) =
      π⁻¹ * (‖z‖^(2*n) * exp (-‖z‖^2)) := by rw [pdf,smul_eq_mul]; ring
  simp_rw [he]
  rw [integral_const_mul,h]
  field_simp

theorem norm_moment_integrable (n : ℕ) :
    Integrable (fun z => ‖z‖^(2*n)) standardOne := by
  by_contra hn
  have h := norm_moment n
  rw [integral_undef hn] at h
  exact (show (0 : ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n).ne h

theorem exp_moment {t : ℝ} (ht : t < 1) :
    (∫ z, exp (t * ‖z‖^2) ∂standardOne) = (1-t)⁻¹ := by
  rw [one_integral]
  have he (z : ℂ) :
      pdf z • exp (t * ‖z‖^2) = π⁻¹ * exp (-(1-t) * ‖z‖^2) := by
    rw [pdf,smul_eq_mul,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,radial (sub_pos.mpr ht),← mul_assoc,inv_mul_cancel₀ Real.pi_pos.ne',
    one_mul]

def rotation (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := c * z
  invFun z := c⁻¹ * z
  left_inv _ := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)) _
  right_inv _ := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)) _
  map_add' := mul_add c
  map_smul' := by intro z v; rw [mul_smul_comm]; rfl
  norm_map' := by intro z; change ‖c*z‖ = ‖z‖; rw [norm_mul,hc,one_mul]

theorem rotation_integral {c : ℂ} (hc : ‖c‖ = 1) (f : ℂ → ℂ) :
    (∫ z, f (c*z) ∂standardOne) = ∫ z, f z ∂standardOne := by
  let e := rotation c hc
  rw [one_integral,one_integral,← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => pdf z • f z)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change pdf z • f (c*z) = pdf (c*z) • f (c*z)
  rw [pdf,pdf,norm_mul,hc,one_mul]

theorem pow_separate {n m : ℕ} (hne : n ≠ m) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ conj c ^ n * c ^ m ≠ 1 := by
  let c := Complex.exp (2 * Real.pi * Complex.I / (↑(n+m+1) : ℂ))
  have hp : IsPrimitiveRoot c (n+m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [Complex.norm_exp]
    simp [Complex.div_re]
  refine ⟨c,hc,fun h => hne (hp.pow_inj (by omega) (by omega) ?_)⟩
  have hu : conj c ^ n * c ^ n = 1 := by
    rw [← mul_pow, Complex.conj_mul',hc]
    simp
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (hu.trans h.symm)

theorem monomial_moment (n m : ℕ) :
    (∫ z, conj z ^ n * z ^ m ∂standardOne) = if n = m then (n.factorial : ℂ) else 0 := by
  by_cases he : n = m
  · subst m
    rw [ite_eq_left rfl,← Complex.ofReal_natCast, ← norm_moment,← integral_complex_ofReal]
    simp [pow_mul,← mul_pow,Complex.conj_mul']
  rw [ite_eq_right he]
  obtain ⟨c,hc,hn⟩ := pow_separate he
  let f : ℂ → ℂ := fun z => conj z ^ n * z ^ m
  have h := rotation_integral hc f
  have ht (z : ℂ) : f (c*z) = (conj c ^ n * c ^ m) * f z := by
    unfold f
    rw [map_mul,mul_pow,mul_pow]
    ring
  simp_rw [ht] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp (show (conj c ^ n * c ^ m - 1) * (∫ z, f z ∂standardOne) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end QuantumSwitch.Gaussian
