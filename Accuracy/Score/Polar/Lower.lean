import Accuracy.Score.Polar.Compare
import Accuracy.Score.Lower

/-!
# The query lower bound via the smooth physical density

Only the estimates for the projected records and the final scalar
inequalities are reused here. The score comparison uses the measure
on physical matrices from Polar.score_parts.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar
open Parameters

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p w c ε z : ℝ} {n ℓ : ℕ} (D : Family I)

theorem impossible (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w)
    (hp : 0 < p) (hq : p ≤ γ) (hz : z ≤ η*p) (hz' : 0 ≤ z)
    (hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2)
    (hlen : ∀ j, D.q j ≤ ℓ)
    (h : ∀ K L, Test p K L → ∃ W, D.Approx K L p w z ℓ W) :
    False := by
  apply Parameters.impossible hk hw hp hq hz hz' hs
  refine Polar.obstruction (m := fun jb : Σ j, D.B j => D.m jb.1) (q := fun jb => D.q jb.1)
    (D.surviving α) (D.indices β) α_pos.le hp (hq.trans (γ_small.trans (by norm_num)))
    (fun jb _ => keep_low _ _ _) (fun jb _ => hlen jb.1) ?_ ?_
  · intro K L ht
    rw [D.physical_eq]
    exact (h K L ht).choose_spec.projected_mass ht hp α_pos β_pos
  · intro K L ht
    rw [D.physical_eq]
    exact (h K L ht).choose_spec.projected_error ht hp α_pos β_pos

theorem lower (A : D.J → Type) [∀ j, Fintype (A j)]
    (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c) (h : Models D A w c ε n) :
    Score.rate c * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  have hr := rate_pos c
  have ht := (Real.sqrt_le_iff).mpr ⟨(by positivity : 0 ≤ Score.rate c / 2),he⟩
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hε)).mpr
  by_contra! hn
  let ℓ := max n (Fintype.card I ^ 2)
  have hk' : Fintype.card I ^ 2 ≤ ℓ := le_max_right _ _
  have hn' : n ≤ ℓ := le_max_left _ _
  have hℓ : (ℓ : ℝ) * Real.sqrt ε < Score.rate c * (Fintype.card I : ℝ)^2 := by
    rcases le_total (Fintype.card I ^ 2) n with h₁|h₁
    · simpa only [ℓ,max_eq_left h₁] using hn
    rw [show ℓ = Fintype.card I ^ 2 from max_eq_right h₁,Nat.cast_pow,mul_comm]
    exact mul_lt_mul_of_pos_right (ht.trans_lt (half_lt_self hr)) (by positivity)
  let p := γ * (Fintype.card I : ℝ)^2 / ℓ
  have hl : (0 : ℝ) < ℓ := by
    exact_mod_cast (show 0 < ℓ from (pow_pos Fintype.card_pos 2).trans_le hk')
  have hp : 0 < p := div_pos (mul_pos γ_pos (by positivity)) hl
  have hq : p ≤ γ := (div_le_iff₀ hl).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') γ_pos.le)
  have hs : (ℓ : ℝ) * p = γ * (Fintype.card I : ℝ)^2 := mul_div_cancel₀ _ hl.ne'
  have hc : (1 : ℝ) ≤ max c 1 := le_max_right _ _
  have hz : 5 * max c 1 * Real.sqrt ε ≤ η*p := by
    rw [Score.rate, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hℓ
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_left_comm _ η,hs]
    linarith only [hℓ]
  have hd : max c 1 * ε ≤ p := by
    have h₀ := he.trans (threshold_le_one c)
    have h₁ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith : ε^2 ≤ ε))
      (by positivity : 0 ≤ max c 1)
    have h₂ := mul_le_of_le_one_left hp.le (show η ≤ 1 by norm_num [η])
    linarith [show 0 ≤ max c 1 * Real.sqrt ε by positivity]
  refine Polar.impossible D hk hw hp hq hz (by positivity) hs (fun j => (h.1 j).trans hn') ?_
  intro K L ht'
  obtain ⟨V,hV⟩ := h.2 p hp (hq.trans γ_small) K L ht'
  exact ⟨_,(hV.enlarge (le_max_left c 1) hε.le).approx ht' hw' hc hp
    (hq.trans (γ_small.trans (by norm_num))) hd hn'⟩

end QuantumSwitch.Accuracy.Score.Polar
