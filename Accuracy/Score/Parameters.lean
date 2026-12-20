import Accuracy.Score.Budget

/-!
# One explicit choice of all absolute score cutoffs

The powers of ten are chosen only for a short arithmetic certificate.
The branch degrees and the expected number of erasures need upper bounds
by ℓ and 2ℓp, respectively. Thus ℓ can also be a virtual padding length.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score.Parameters
open Matrix QIT

def α : ℝ := 1 / 1000
def β : ℝ := 1 / 10^20
def γ : ℝ := 1 / 10^30
def η : ℝ := 1 / 10^16

theorem α_pos : 0 < α := by norm_num [α]
theorem β_pos : 0 < β := by norm_num [β]
theorem γ_pos : 0 < γ := by norm_num [γ]
theorem η_pos : 0 < η := by norm_num [η]
theorem γ_small : γ ≤ 1/8 := by norm_num [γ]

variable {p w z : ℝ} {ℓ : ℕ}

theorem loss_small (hp : 0 < p) (hz : z ≤ η*p) : lossBound p z α β ≤ p/10^15 := by
  unfold lossBound α β
  unfold η at hz
  linarith

theorem change_small (hp : 0 < p) (hz : z ≤ η*p) : changeBound p z α β ≤ p/10^6 := by
  have he := loss_small hp hz
  have hs : Real.sqrt (3*p) * Real.sqrt (lossBound p z α β) ≤ p/10^7 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left he hp.le]
  unfold changeBound
  linarith

variable {I : Type} [Fintype I] [Nonempty I]

theorem error_small (hq : p ≤ γ) (hp : 0 < p) (hz : z ≤ η*p)
    (hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2) :
    errorBound I ℓ p z α β ≤ p/10^5 := by
  have ht : 4 * ℓ * p / (β * (Fintype.card I : ℝ)^2) = 4 * γ / β := by
    rw [mul_assoc, hs]
    have := β_pos
    field_simp
  have he := change_small hp hz
  rw [errorBound, ht]
  unfold η at hz
  unfold γ at hq
  unfold β at he
  unfold γ β
  nlinarith [mul_le_mul_of_nonneg_right hq hp.le]

theorem cost_small (hp : 0 < p)
    (hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2) :
    scoreCost I α p ℓ ≤ 1/1000 := by
  have he : scoreCost I α p ℓ = α/2 + γ := by
    unfold scoreCost
    field_simp
    linarith
  rw [he]
  norm_num [α,γ]

omit [Nonempty I] in
theorem target_large (hk : 2 ≤ Fintype.card I) (hp : 0 < p) (hw : 1/3 ≤ w) :
    p/8 ≤ w*p/2 * (1 - 1/(Fintype.card I : ℝ)^2) := by
  have ht : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have hu : 1 / (Fintype.card I : ℝ)^2 ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hw' : 0 ≤ w := by linarith
  exact (show p/8 = (1/3*p/2) * (3/4) by ring).le.trans
    (mul_le_mul (by gcongr) (by linarith) (by norm_num) (by positivity))

theorem impossible (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w)
    (hp : 0 < p) (hq : p ≤ γ) (hz : z ≤ η*p) (hz' : 0 ≤ z)
    (hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2)
    (h : w * p / 2 * (1 - 1 / (Fintype.card I : ℝ)^2) ≤
      scoreCost I α p ℓ * (3*p + changeBound p z α β) + 1024 * errorBound I ℓ p z α β) :
    False := by
  have he := error_small hq hp hz hs
  have hc := change_small hp hz
  have hm := mul_le_mul (cost_small hp hs)
    (show 3*p + changeBound p z α β ≤ 4*p by linarith)
    (by unfold changeBound lossBound; have := α_pos; have := β_pos; positivity)
    (by norm_num)
  linarith [target_large hk hp hw]

theorem obstruction [DecidableEq I] (D : Family I) (hk : 2 ≤ Fintype.card I)
    (hw : 1/3 ≤ w) (hp : 0 < p) (hq : p ≤ γ) (hz : z ≤ η*p) (hz' : 0 ≤ z)
    (hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2)
    (hlen : ∀ j, D.q j ≤ ℓ)
    (h : ∀ K L, Test p K L → ∃ W, D.Approx K L p w z ℓ W) :
    False :=
  impossible hk hw hp hq hz hz' hs
    (D.score_obstruction hp (hq.trans (γ_small.trans (by norm_num))) α_pos β_pos hz' hlen h)

end QuantumSwitch.Accuracy.Score.Parameters
