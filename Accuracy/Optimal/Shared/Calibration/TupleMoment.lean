import Accuracy.Optimal.Shared.Calibration.Tuple

/-! # Tensorization of the rotation bound -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

def tensorCost (n : ℕ) : ℝ := 8^n * 65536

theorem tensorCost_min (n : ℕ) : 65536 ≤ tensorCost n := by
  unfold tensorCost
  exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

theorem tensorCost_pos (n : ℕ) : 0 < tensorCost n := by unfold tensorCost; positivity

theorem tensorCost_step (n : ℕ) : tensorCost (n+1) = 8*tensorCost n := by
  rw [tensorCost,tensorCost,pow_succ']
  ring

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n m : ℕ} {B : ℝ}

def oscillation (f : Orient T n → ℝ) (z : Fin n → Pairs T) : ℝ :=
  f (side z).2 - f (side z).1

theorem Selective.first_moment {f : Orient T (n+1) → ℝ} (h : Selective f B)
    (hb : 0 ≤ B) (hm : 0 < m) (x : Orient T n) :
    (∫ p : Pairs T, |f (prepend p.2 x) - f (prepend p.1 x)|^(2*m) ∂law T) ≤
      (tensorCost n * B^2*m / Fintype.card T)^m := by
  obtain ⟨g,hg,hl,he⟩ := h.head x
  simp_rw [← he]
  refine (haar_moment hg hb hl hm).trans ?_
  have := tensorCost_min n
  gcongr

theorem Selective.twins_moment {f : Orient T n → ℝ} (h : Selective f B)
    (hb : 0 ≤ B) (hm : 0 < m) :
    (∫ p, |oscillation f p|^(2*m) ∂twins T n) ≤
      (tensorCost n * B^2*m / Fintype.card T)^m := by
  induction n with
  | zero =>
    have he (p : Fin 0 → Pairs T) : oscillation f p = 0 :=
      sub_eq_zero.mpr (congrArg f (Subsingleton.elim _ _))
    simp only [he,abs_zero,zero_pow (show 2*m ≠ 0 by omega),integral_zero]
    unfold tensorCost
    positivity
  | succ n ih =>
    have : SecondCountableTopology (Pairs T) := inferInstance
    have : OpensMeasurableSpace (Fin n → Pairs T) := Pi.opensMeasurableSpace
    let g := fun z : Pairs T × (Fin n → Pairs T) =>
      |f (prepend z.1.2 (side z.2).2) - f (prepend z.1.1 (side z.2).2)|^(2*m)
    let r := fun z : Pairs T × (Fin n → Pairs T) =>
      |oscillation (fun t => f (prepend z.1.1 t)) z.2|^(2*m)
    let μ := (law T).prod (twins T n)
    let C := tensorCost n * B^2*m / Fintype.card T
    have hf := h.1
    have hg : Integrable g μ := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold g
      fun_prop
    have hr : Integrable r μ := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold r oscillation
      fun_prop
    have hg' : (∫ z, g z ∂μ) ≤ C^m := by
      rw [integral_prod_symm _ hg]
      refine (integral_mono hg.integral_prod_right (integrable_const (C^m))
        (fun x => h.first_moment hb hm (side x).2)).trans_eq ?_
      simp
    have hr' : (∫ z, r z ∂μ) ≤ C^m :=
      product_average hr fun p => ih (h.tail p.1)
    have hi : Integrable
        (fun z : Pairs T × (Fin n → Pairs T) =>
          |oscillation f (prepend z.1 z.2)|^(2*m)) μ := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      simp only [oscillation,side_prepend]
      fun_prop
    rw [twins_integral]
    refine (integral_mono hi ((hg.add hr).const_mul ((4:ℝ)^m)) ?_).trans ?_
    · intro z
      simp only [g,r,oscillation,side_prepend,Pi.add_apply]
      refine le_trans (le_of_eq ?_) (abs_add_power
        (f (prepend z.1.2 (side z.2).2) - f (prepend z.1.1 (side z.2).2))
        (f (prepend z.1.1 (side z.2).2) - f (prepend z.1.1 (side z.2).1)) m)
      rw [sub_add_sub_cancel]
    · simp only [Pi.add_apply]
      rw [integral_const_mul,integral_add hg hr]
      refine (mul_le_mul_of_nonneg_left (add_le_add hg' hr') (by positivity)).trans ?_
      have hc : 0 ≤ C := by unfold C tensorCost; positivity
      rw [← two_mul]
      have hh : (2:ℝ) ≤ 2^m := le_self_pow₀ (by norm_num) hm.ne'
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
        (pow_nonneg hc m)) (by positivity)).trans_eq ?_
      rw [← mul_pow,← mul_pow,tensorCost_step]
      unfold C
      congr 1
      ring

theorem Selective.pair_moment {f : Orient T n → ℝ} (h : Selective f B)
    (hb : 0 ≤ B) (hm : 0 < m) :
    (∫ z : Orient T n × Orient T n, |f z.2 - f z.1|^(2*m)
       ∂(draws T n).prod (draws T n)) ≤ (tensorCost n * B^2*m / Fintype.card T)^m := by
  have hc : Continuous (fun z : Orient T n × Orient T n => |f z.2 - f z.1|^(2*m)) :=
    ((h.1.comp continuous_snd).sub (h.1.comp continuous_fst)).abs.pow _
  rw [← Gaussian.pull_integral side_preserving hc.aestronglyMeasurable]
  exact h.twins_moment hb hm

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
