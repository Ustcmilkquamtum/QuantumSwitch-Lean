import Accuracy.TwoSidedCorrection.ProfileSizes

/-!
# Conditioning by the same denominator at adjacent levels

The singular-value ratio is unchanged even if the amplitude of the
shorter shape is zero. No lower bound on the probability of the chosen
size is needed.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Finset Ports

noncomputable section

variable {d n : ℕ} {a : YoungDiagram → ℝ} {p δ : ℝ}

def scaled (a : YoungDiagram → ℝ) (p : ℝ) (ν : YoungDiagram) := a ν / Real.sqrt p

theorem occupied_scale (hp : 0 < p) : occupied n (scaled a p) = occupied n a := by
  ext ν
  simp only [mem_occupied, scaled, ne_eq, div_eq_zero_iff, (Real.sqrt_pos.mpr hp).ne',
    or_false]

theorem family_scale (hp : 0 < p) (ha : Family d n a) : Family d n (scaled a p) := by
  unfold Family
  rw [occupied_scale hp]
  exact ha

theorem mass_scale (hp : 0 < p) : mass n (scaled a p) = mass n a / p := by
  rw [mass, occupied_scale hp, mass, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by rw [scaled, div_pow, Real.sq_sqrt hp.le]

theorem singular_scale (hp : 0 < p) (q : Edge) :
    singular d (scaled a p) (scaled a p) q = singular d a a q := by
  rw [singular, singular, scaled, scaled, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hp).ne' _ _

theorem law_scale_mass (hp : 0 < p) (f : Edge → ℝ) :
    law d n (scaled a p) f = law d n a f / p := by
  rw [law, law, edges, occupied_scale hp, edges, Finset.sum_div]
  exact sum_congr rfl fun q _ => by
    rw [probability, probability, scaled, div_pow, Real.sq_sqrt hp.le]
    ring

theorem loss_scale (hp : 0 < p) : loss d n (scaled a p) (scaled a p) = loss d n a a / p := by
  simp only [loss, mass_scale hp, law_scale_mass hp, singular_scale hp, sub_div]

theorem condition (hd : 0 < d) (hn : d ^ 2 ≤ n+1)
    (h₀ : Family d n a) (h₁ : Family d (n+1) a) (ha : ∀ ν, 0 ≤ a ν)
    (hp : 0 < mass (n+1) a)
    (he : totalError d n a ≤ mass (n+1) a * δ ^ 6) :
    Chosen d n (scaled a (mass (n+1) a)) (scaled a (mass (n+1) a)) δ := by
  have hl : 0 ≤ loss d n a a := by
    rw [loss_sum hd h₀ h₁]
    exact sum_nonneg (fun _ _ => leak_nonneg)
  have hs : 0 ≤ law d n a (fun p => (singular d a a p - 1) ^ 6) :=
    law_nonneg fun _ _ => by positivity
  unfold totalError at he
  have ht : ∀ ν, 0 ≤ scaled a (mass (n+1) a) ν :=
    fun ν => div_nonneg (ha ν) (Real.sqrt_nonneg _)
  refine ⟨hn, family_scale hp h₁, family_scale hp h₀, ht, ht, ?_, ?_, ?_⟩
  · rw [mass_scale hp, div_self hp.ne']
  · simp only [law_scale_mass hp, singular_scale hp]
    exact (div_le_iff₀ hp).mpr (by linarith)
  rw [loss_scale hp]
  exact (div_le_iff₀ hp).mpr (by linarith)

end

end QuantumSwitch.Accuracy.TwoSided.Profile
