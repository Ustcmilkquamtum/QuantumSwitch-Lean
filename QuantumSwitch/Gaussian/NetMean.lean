import QuantumSwitch.Gaussian.NetMoment
import QuantumSwitch.Gaussian.NormPower

/-! # Finite upper bound for the trace used in both Wick comparisons -/

open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

theorem op_moment (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    {p : ℕ} (hp : 0 < p) :
    Integrable (fun x => ‖array x‖^(2*p)) (standard (I × J)) ∧
    (∫ x, ‖array x‖^(2*p) ∂standard (I × J)) ≤
      4^p * (9^(2*Fintype.card I) * (9^(2*Fintype.card J) * (p.factorial:ℝ))) := by
  obtain ⟨s,hs⟩ := sphere_net I (by decide : 0 < 4)
  obtain ⟨r,hr⟩ := sphere_net J (by decide : 0 < 4)
  have hv (u) (hu : u ∈ s) := integrable_finsetSum r
    (fun v h => test_integrable (hs.unit u hu) (hr.unit v h) p)
  have hi := integrable_finsetSum s hv
  have hf : Integrable (fun x => ‖array x‖^(2*p)) (standard (I × J)) := by
    refine (hi.const_mul (4^p : ℝ)).mono' (array_continuous.norm.pow _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact net_moment hs hr x hp
  refine ⟨hf,(integral_mono hf (hi.const_mul (4^p : ℝ)) (fun x => net_moment hs hr x hp)).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum s hv]
  have h (u) (hu : u ∈ s) : (∫ x, ∑ v ∈ r, sampleTest x u v ^ (2*p) ∂standard (I × J)) =
      r.card * (p.factorial:ℝ) := by
    rw [integral_finsetSum r (fun v h => test_integrable (hs.unit u hu) (hr.unit v h) p)]
    exact (sum_congr rfl (fun v h => mean_test (hs.unit u hu) (hr.unit v h) p)).trans
      (by rw [sum_const,nsmul_eq_mul])
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  gcongr
  · exact_mod_cast hs.size
  · exact_mod_cast hr.size

theorem square_bound (k : ℕ) :
    (4:ℝ)^(2*k) * (9^(2*k) * (9^(2*k) * (Nat.factorial (2*k):ℝ))) ≤
      (648 * (k:ℝ))^(2*k) := by
  have hf : (Nat.factorial (2*k):ℝ) ≤ ((2*k:ℕ):ℝ)^(2*k) := by
    exact_mod_cast Nat.factorial_le_pow (2*k)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow,← mul_pow]
  push_cast
  ring

theorem square_trace (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hi : Integrable (fun x => ((array x)ᴴ * array x) ^ (2*Fintype.card I) |>.trace.re)
      (standard (I × I))) :
    (∫ x, (((array x)ᴴ * array x) ^ (2*Fintype.card I)).trace.re ∂standard (I × I)) ≤
      Fintype.card I * (648 * (Fintype.card I:ℝ))^(2*Fintype.card I) := by
  have h := op_moment I I (show 0 < 2*Fintype.card I by positivity)
  refine (integral_mono hi (h.1.const_mul _) (fun x => gram_trace_le (array x) _)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.2.trans (square_bound _)) (by positivity)

end QuantumSwitch.Gaussian
