import Accuracy.Optimal.Shared.Calibration.CubeNet
import Accuracy.Optimal.Shared.Calibration.MeanBound

/-! # One link in the finite calibration chain -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k n : ℕ} [NeZero k] {b : ℝ} {Ω : Set (Orient (Pair k) n)}
  {f : Orient (Pair k) n → CMatrix (Pair k)}

def bump (n : ℕ) := 1 + 32 * spread n

theorem bump_ge (n : ℕ) : 1 ≤ bump n := by
  unfold bump
  linarith [spread_pos n]

def notice (k n : ℕ) (b : ℝ) := bump n * b / Real.sqrt k

theorem notice_pos (hb : 0 < b) : 0 < notice k n b := by
  have h := zero_lt_one.trans_le (bump_ge n)
  have hk := NeZero.pos k
  unfold notice
  positivity

theorem notice_gap (hb : 0 < b) {p q : Orient (Pair k) n}
    (h : notice k n b ≤ b * gap p q) :
    spread n * Real.sqrt (((1024*k:ℕ):ℝ) / Fintype.card (Pair k)) ≤ gap p q := by
  have hk := NeZero.pos k
  have he : Real.sqrt (((1024*k:ℕ):ℝ) / Fintype.card (Pair k)) = 32/Real.sqrt k := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity),div_pow,
      Real.sq_sqrt (by positivity)]
    simp only [Pair,Fintype.card_prod,Fintype.card_fin]
    push_cast
    field_simp
    ring
  rw [he]
  apply le_of_mul_le_mul_left _ hb
  refine le_trans ?_ h
  rw [notice,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold bump
  nlinarith

theorem notice_ratio (hb : 0 < b) :
    (2*((k:ℝ)^2*b) + notice k n b) / notice k n b ≤ 3*Real.exp (3*k) := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (NeZero.one_le : 1 ≤ k)
  have hb' := bump_ge n
  have hs : Real.sqrt k ≤ (k:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hk (by decide)⟩
  have hz : b ≤ (k:ℝ) * notice k n b := by
    rw [notice,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs hb.le).trans (by
      rw [mul_comm b]
      gcongr
      exact le_mul_of_one_le_left hb.le hb')
  have h₁ : (k:ℝ)^3 ≤ Real.exp (3*k) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k:ℝ)]) _
  rw [div_le_iff₀ (notice_pos hb)]
  have h₂ : 1 ≤ Real.exp (3*k) := Real.one_le_exp (by positivity)
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (notice_pos (k:=k) (n:=n) hb).le)
  nlinarith only [h₃,mul_le_mul_of_nonneg_right h₂ (notice_pos (k:=k) (n:=n) hb).le,
    mul_le_mul_of_nonneg_left hz (sq_nonneg (k:ℝ))]

def centerAt (f : Orient (Pair k) n → CMatrix (Pair k)) (p : Orient (Pair k) n) :=
  f p - ∫ q, f q ∂draws (Pair k) n

theorem link_tail (hΩ : MeasurableSet Ω) (hw : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-1024*k))
    (hf : Continuous f) (hc : Control Ω f b) (hb : 0 < b)
    (hu : ∀ p, ‖f p‖ ≤ k^2*b)
    {s : Finset (VecK k)} (hs : SphereNet 4 s) {x : Four k} (hx : x ∈ four s) :
    (draws (Pair k) n).real {p | p ∈ Ω ∧ 4*notice k n b ≤ ‖coeff x (centerAt f p)‖} ≤
      24 * Real.exp (-1021*k) := by
  let μ := draws (Pair k) n
  let g := fun p => coeff x (f p)
  have hk := NeZero.pos k
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he (p) : coeff x (centerAt f p) = g p - ∫ q, g q ∂μ := by
    rw [centerAt,map_sub]
    exact congrArg (g p - ·) ((coeff x).toContinuousLinearMap.integral_comp_comm hi).symm
  have hg : Continuous g := (coeff x).continuous_of_finiteDimensional.comp hf
  simp_rw [he]
  refine (centered_norm hΩ hg (by positivity : 0 ≤ (k:ℝ)^2*b)
    (fun p => (four_bound hs hx _).trans (hu p)) (notice_pos hb)
    (by positivity : 0 < 1024*k) ?_).trans ?_
  · intro p hp q hq h
    unfold g at h
    rw [← map_sub] at h
    exact notice_gap hb (h.trans ((four_bound hs hx _).trans
      ((op_le_hs _).trans (hc.lip p hp q hq))))
  push_cast
  rw [← neg_mul,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl hw)
    (notice_ratio hb) (by have := notice_pos (k:=k) (n:=n) hb; positivity)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [← two_mul,show (-1021:ℝ)*k = -1024*k + 3*k by ring,Real.exp_add]
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
