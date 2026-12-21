import Accuracy.Optimal.Directional.Prefix

/-!
# A direction-independent budget valid at every prefix

This is the two-net trace estimate from `Shared.Signed.Billing`, using
the full experiment's exponential budget even at a shorter prefix.
No lower bound on the number of released sites is needed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

namespace Moment

open Signed Gaussian

variable {s : Finset (Vec (Fin k))} (hs : TestNet s)
  {c d : Bit} {A t : ℝ} {ρ : CMatrix (Tape k q)}

theorem test_price (hm : Moment ρ A t) (h : c ≠ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (a b : Axes k) :
    price ρ ((‖(probe b c d t).det‖⁻¹)^Fintype.card (Data k) •
      (a.rep q).act (probe b c d t)⁻¹) ≤ Real.exp ((A+2)*k) := by
  have he := hm a b c d h
  rw [price_smul]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (probe_size b h ht ht')
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem tariff_price (hn : s.card ≤ 9^(2*k)) (hρ : ρ.trace.re ≤ 1)
    (hm : Moment ρ A t) (hA : 1 ≤ A) (h : c ≠ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (a : Axes k) :
    price ρ (tariff hs q a c d t) ≤ 2 * Real.exp ((A+38)*k) := by
  rw [tariff,price_add,price_one,two_mul]
  refine add_le_add (hρ.trans (Real.one_le_exp_iff.mpr ?_)) ?_
  · exact mul_nonneg (by linarith) (by positivity)
  refine (price_sum_le (fun i => test_price hm h.symm ht ht' a (axes hs d i))).trans ?_
  refine (mul_le_mul_of_nonneg_right (index_size hn) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem budget_price (hn : s.card ≤ 9^(2*k)) (hρ : ρ.trace.re ≤ 1)
    (hm : Moment ρ A t) (hA : 1 ≤ A) (h : c ≠ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    price ρ (budget hs q c d t (A+80)) ≤ 3 * scale (A+80) t := by
  rw [budget,price_smul,price_add,price_one,price_smul,mul_comm 3]
  refine mul_le_mul_of_nonneg_left ?_ (scale_nonneg _ _)
  have he : price ρ (∑ i, tariff hs q (axes hs c i) c d t) ≤
      2 * Real.exp ((A+74)*k) := by
    refine (price_sum_le fun i =>
      tariff_price hs hn hρ hm hA h ht ht' (axes hs c i)).trans ?_
    refine (mul_le_mul_of_nonneg_right (index_size hn) (by positivity)).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have hb := mul_le_mul_of_nonneg_left he (Real.exp_pos (-((A+80)*k))).le
  rw [mul_left_comm (Real.exp _) 2,← Real.exp_add] at hb
  have hx : Real.exp (-((A+80)*k) + (A+74)*k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ (k : ℝ) by positivity])
  linarith

theorem second (hn : s.card ≤ 9^(2*k)) (hρ : ρ.trace.re ≤ 1)
    (hm : Moment ρ A t) (hA : 1 ≤ A) (h : c ≠ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hts : t^2 < 1) :
    let P := (16:ℝ) • CFC.sqrt (budget hs q c d t (A+80))
    price ρ (Pᴴ * P) ≤ 768 * scale (A+80) t := by
  intro P
  unfold P
  rw [conjTranspose_smul,star_trivial,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    Matrix.smul_mul,Matrix.mul_smul,CFC.sqrt_mul_sqrt_self _
      (budget_nonneg hs q h hts _),price_smul,price_smul]
  linarith [budget_price hs hn hρ hm hA h ht ht']

end Moment

end QuantumSwitch.Accuracy.Optimal.Directional
