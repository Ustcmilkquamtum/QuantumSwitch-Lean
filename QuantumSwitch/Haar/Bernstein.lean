import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Positivity

/-!
# A Bernstein estimate for finite frequency bands

For a finite family of vectors in a complex normed space, multiplying
each coefficient by its integer frequency costs at most a constant
times the largest frequency. We clear negative powers, apply the
maximum modulus principle to both the polynomial and its reciprocal,
and use Cauchy's estimate at one.
-/

noncomputable section
namespace QuantumSwitch.Haar

open Complex Metric

variable {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {s : Finset ι} {κ : ι → ℤ} {v : ι → A} {n : ℕ} {B : ℝ}

private def bandLift (s : Finset ι) (κ : ι → ℤ) (v : ι → A) (n : ℕ) (z : ℂ) : A :=
  ∑ i ∈ s, z ^ ((n : ℤ) + κ i).toNat • v i

private theorem band_diff (s : Finset ι) (κ : ι → ℤ) (v : ι → A) (n : ℕ) :
    Differentiable ℂ (bandLift s κ v n) := by
  unfold bandLift
  exact Differentiable.fun_sum fun i _ =>
    (differentiable_id.pow ((n : ℤ) + κ i).toNat).smul_const _

private theorem band_lift (hk : ∀ i ∈ s, |κ i| ≤ (n : ℤ)) (v : ι → A)
    {z : ℂ} (hz : z ≠ 0) :
    bandLift s κ v n z = z ^ n • ∑ i ∈ s, z ^ κ i • v i := by
  rw [bandLift, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : 0 ≤ (n : ℤ) + κ i := by have := abs_le.mp (hk i hi); omega
  rw [← zpow_natCast, Int.toNat_of_nonneg h, zpow_add₀ hz, zpow_natCast, mul_smul]

private theorem band_deriv (hk : ∀ i ∈ s, |κ i| ≤ (n : ℤ)) (v : ι → A) :
    deriv (bandLift s κ v n) 1 =
      (n : ℂ) • (∑ i ∈ s, v i) + ∑ i ∈ s, (κ i : ℂ) • v i := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply HasDerivAt.deriv
  unfold bandLift
  apply HasDerivAt.fun_sum
  intro i hi
  have h : 0 ≤ (n : ℤ) + κ i := by have := abs_le.mp (hk i hi); omega
  have he : (((n : ℤ) + κ i).toNat : ℂ) = (n : ℂ) + κ i := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_add, Int.cast_natCast]
  simpa only [one_pow, mul_one, he, add_smul] using
    (hasDerivAt_pow ((n : ℤ) + κ i).toNat (1 : ℂ)).smul_const (v i)

private theorem band_inside (hk : ∀ i ∈ s, |κ i| ≤ (n : ℤ))
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ s, z ^ κ i • v i‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bandLift s κ v n z‖ ≤ B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
    (band_diff s κ v n).diffContOnCl _ (z := z)
  · simpa [closure_ball _ one_ne_zero, mem_closedBall] using hz
  · intro w hw
    have he : ‖w‖ = 1 := by simpa [frontier_ball _ one_ne_zero, mem_sphere] using hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
    rw [band_lift hk v hw0, norm_smul, norm_pow, he, one_pow, one_mul]
    exact h w he

private theorem band_outside (hk : ∀ i ∈ s, |κ i| ≤ (n : ℤ))
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ s, z ^ κ i • v i‖ ≤ B)
    {z : ℂ} (hz : 1 < ‖z‖) :
    ‖bandLift s κ v n z‖ ≤ ‖z‖ ^ n * (‖z‖ ^ n * B) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  have hk' : ∀ i ∈ s, |(-κ i)| ≤ (n : ℤ) := fun i hi => by simpa using hk i hi
  have h' (w : ℂ) (hw : ‖w‖ = 1) : ‖∑ i ∈ s, w ^ (-κ i) • v i‖ ≤ B := by
    simpa only [zpow_neg, inv_zpow] using h w⁻¹ (by rw [norm_inv, hw, inv_one])
  have hzinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
  have hrev := band_inside (κ := fun i => -κ i) hk' h' hzinv
  rw [band_lift (κ := fun i => -κ i) hk' v (inv_ne_zero hz0), norm_smul, norm_pow,
    norm_inv, inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖z‖ ^ n)] at hrev
  simp only [zpow_neg, inv_zpow, inv_inv] at hrev
  rw [band_lift hk v hz0, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left hrev (by positivity)

/-- Vector-valued Bernstein estimate on a finite Laurent polynomial.
Repeated frequencies and zero bandwidth are allowed. -/
theorem bernstein_band (s : Finset ι) (κ : ι → ℤ) (v : ι → A)
    (hk : ∀ i ∈ s, |κ i| ≤ (n : ℤ))
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ s, z ^ κ i • v i‖ ≤ B) :
    ‖∑ i ∈ s, (κ i : ℂ) • v i‖ ≤ (Real.exp 1 ^ 2 + 1) * n * B := by
  have h0 : ‖∑ i ∈ s, v i‖ ≤ B := by simpa using h 1 (by simp)
  have hB := (norm_nonneg _).trans h0
  by_cases hn : n = 0
  · have hz : ∑ i ∈ s, (κ i : ℂ) • v i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hκ : κ i = 0 := by have := abs_le.mp (hk i hi); omega
      simp [hκ]
    simp [hn,hz]
  have hr : 0 < (n : ℝ)⁻¹ := by positivity
  have hs (z : ℂ) (hz : z ∈ sphere (1 : ℂ) (n : ℝ)⁻¹) :
      ‖bandLift s κ v n z‖ ≤ Real.exp 1 ^ 2 * B := by
    rcases le_or_gt ‖z‖ 1 with hz1|hz1
    · exact (band_inside hk h hz1).trans
        (le_mul_of_one_le_left hB (one_le_pow₀ (Real.one_le_exp (by norm_num))))
    have hz2 : ‖z‖ ≤ 1 + (n : ℝ)⁻¹ := by
      rw [mem_sphere, dist_eq_norm] at hz
      simpa [hz, add_comm] using (norm_add_le (z - 1) (1 : ℂ))
    have hg : ‖z‖ ^ n ≤ Real.exp 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) hz2 n).trans Real.one_add_inv_pow_le_exp
    rw [sq, mul_assoc]
    exact (band_outside hk h hz1).trans (by gcongr)
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (band_diff s κ v n).diffContOnCl hs
  rw [band_deriv hk, div_inv_eq_mul] at hd
  have ht := norm_sub_le ((n : ℂ) • (∑ i ∈ s, v i) + ∑ i ∈ s, (κ i : ℂ) • v i)
    ((n : ℂ) • ∑ i ∈ s, v i)
  rw [add_sub_cancel_left, norm_smul, Complex.norm_natCast] at ht
  nlinarith [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ n)]

theorem bernstein_phase (s : Finset ι) (κ : ι → ℤ) (v : ι → A)
    (hk : ∀ i ∈ s, |κ i| ≤ (n : ℤ))
    (h : ∀ θ : ℝ, ‖∑ i ∈ s, Complex.exp (I * θ * κ i) • v i‖ ≤ B) :
    ‖∑ i ∈ s, (κ i : ℂ) • v i‖ ≤ (Real.exp 1 ^ 2 + 1) * n * B := by
  apply bernstein_band s κ v hk
  intro z hz
  have he : Complex.exp (z.arg * I) = z := by simpa [hz] using norm_mul_exp_arg_mul_I z
  have hp (i : ι) : Complex.exp (I * z.arg * κ i) = z ^ κ i := by
    rw [show I * z.arg * κ i = κ i * ((z.arg : ℂ) * I) by ring, exp_int_mul, he]
  simpa only [hp] using h z.arg

end QuantumSwitch.Haar
