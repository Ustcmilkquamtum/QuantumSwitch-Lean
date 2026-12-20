import Accuracy.Score.Approximation

/-!
# The score lemma for homogeneous purified histories

The polynomial data explicitly index, for every pattern, the erasure
registers, the successful matrix entries, and the orthogonal failure
columns. The hypotheses are uniform in the physical channel. The constants
below are independent of these data, the number of histories and the
dimension. A length upper bound suffices without adding actual dummy calls.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Parameters
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def rate (c : ℝ) := η * γ / (5 * max c 1)
def threshold (c : ℝ) := (rate c / 2)^2

theorem rate_pos (c : ℝ) : 0 < rate c := by
  have := η_pos
  have := γ_pos
  unfold rate
  positivity

theorem threshold_pos (c : ℝ) : 0 < threshold c := by
  unfold threshold
  have := rate_pos c
  positivity

theorem threshold_le_one (c : ℝ) : threshold c ≤ 1 := by
  have hp := rate_pos c
  have hr : rate c ≤ 1 := by
    rw [rate, div_le_iff₀ (by positivity)]
    unfold η γ
    linarith [le_max_right c (1 : ℝ)]
  unfold threshold
  nlinarith

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {w c ε : ℝ} {n : ℕ} (D : Family I) (A : D.J → Type) [∀ j, Fintype (A j)]

/-- The physical assumptions are only used for a subinterval of the
allowed matrices at each scale. The same failure coefficients apply to
every scale and every branch. -/
def Models (w c ε : ℝ) (n : ℕ) : Prop :=
  (∀ j, D.q j ≤ n) ∧
  ∀ p, 0 < p → p ≤ 1/8 → ∀ K L : CMatrix I, Test p K L →
    ∃ V, D.Hypotheses A K L w c ε p n V

theorem padded_lower (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ 1) (h : Models D A w c ε n) {ℓ : ℕ}
    (hn : n ≤ ℓ) (hℓ : (Fintype.card I)^2 ≤ ℓ) :
    rate c * (Fintype.card I : ℝ)^2 ≤ (ℓ : ℝ) * Real.sqrt ε := by
  let p := γ * (Fintype.card I : ℝ)^2 / ℓ
  have hl : (0 : ℝ) < ℓ := by
    exact_mod_cast (show 0 < ℓ from (pow_pos Fintype.card_pos 2).trans_le hℓ)
  have hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2 := mul_div_cancel₀ _ hl.ne'
  have hγ := γ_pos
  have hp : 0 < p := by unfold p; positivity
  have hq : p ≤ γ := (div_le_iff₀ hl).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ) hγ.le)
  have hc : (1 : ℝ) ≤ max c 1 := le_max_right _ _
  by_contra! hc'
  have hz : 5 * max c 1 * Real.sqrt ε ≤ η*p := by
    rw [rate, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hc'
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_left_comm _ η, hs]
    linarith
  have hd : max c 1 * ε ≤ p := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith : ε^2 ≤ ε)) (by positivity : 0 ≤ max c 1)
    have h₂ : η ≤ 1 := by norm_num [η]
    have h₃ := mul_le_of_le_one_left hp.le h₂
    linarith [show 0 ≤ max c 1 * Real.sqrt ε by positivity]
  refine Parameters.obstruction D hk hw hp hq hz (by positivity) hs
    (fun j => (h.1 j).trans hn) ?_
  intro K L ht
  obtain ⟨V,hV⟩ := h.2 p hp (hq.trans γ_small) K L ht
  exact ⟨_, (hV.enlarge (le_max_left c 1) hε.le).approx ht hw' hc hp
    (hq.trans (γ_small.trans (by norm_num))) hd hn⟩

theorem lower (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c) (h : Models D A w c ε n) :
    rate c * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  have hp := rate_pos c
  have ht := padded_lower D A hk hw hw' hε (he.trans (threshold_le_one c)) h
    (le_max_left n ((Fintype.card I)^2)) (le_max_right _ _)
  have hn : (Fintype.card I)^2 ≤ n := by
    by_contra! hlt
    rw [max_eq_right hlt.le, Nat.cast_pow, mul_comm (rate c)] at ht
    have ha := (mul_le_mul_iff_right₀
      (show (0 : ℝ) < (Fintype.card I : ℝ)^2 by positivity)).mp ht
    have hb := (Real.sqrt_le_iff).mpr ⟨(by positivity : 0 ≤ rate c / 2), he⟩
    linarith
  rw [max_eq_left hn] at ht
  exact (div_le_iff₀ (by positivity)).mpr ht

end QuantumSwitch.Accuracy.Score
