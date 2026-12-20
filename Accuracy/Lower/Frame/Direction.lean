import Accuracy.Lower.Frame.Interval

/-!
# Directional and causal estimates

The four sorted contributions give the squared k⁻⁴ directional
estimate. The same sort proves the causal zero identity by a last
change in the physical circuit. Both results hold in either colour
direction and on every fixed unmodified input with a spectator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

theorem weight_four {U : Type} [Fintype U] (w x y z : U → ℂ) :
    weight (w+x+y+z) ≤ 4 * (weight w + weight x + weight y + weight z) := by
  rw [add_assoc (w+x)]
  linarith only [weight_add_le (w+x) (y+z), weight_add_le w x, weight_add_le y z]

theorem inv_pow_le (k : ℕ) [NeZero k] : ((k : ℝ)⁻¹)^5 ≤ ((k : ℝ)⁻¹)^4 := by
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k from NeZero.one_le)))

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R S : Type} [DecidableEq R] [Fintype R]
  [DecidableEq S] [Fintype S]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}
  {D : Matrix (S × Fin k) (R × Fin k) ℂ}
  {w : Fin n → Space C (Private k) (Block k R) → ℂ} {z : Space C (Private k) S → ℂ}

omit [Fintype R] in
theorem earlier_of_last (h : ∀ u ∈ B.slots, w u ∈ sector C (Block k R) (b.last u)) :
    Earlier b B w := fun u hu _ ht => Base.earlier (h u hu) ht

theorem finish_causal (hA : A.Fits b) (hcd : c ≠ d)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (hw : Earlier b B w)
    (hz : z ∈ sector C S (b.before 0)) :
    overlap z (finishPairs C B A c d D w) = 0 := by
  rw [finishPairs, overlap_sum_right]
  apply Finset.sum_eq_zero
  intro t ht
  exact Base.before_last (sector_mono (fun _ h j _ => h j (Nat.zero_le _)) hz)
    (finish_last hA hcd D hw t ht)

namespace Motion

variable (m : Motion b B c d P v)

theorem causal (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (hp : B.G.face c d * P = 0)
    (mask : Finset (Pair k)) (D : Matrix (S × Fin k) (R × Fin k) ℂ)
    (hz : z ∈ sector C S (b.before 0)) : overlap z (m.total A mask D) = 0 := by
  have he : Earlier b B (m.same mask) := fun _ hs _ h => m.same_before hB hp mask hs h
  rw [m.total_eq hBA, overlap_add_right, overlap_add_right, overlap_add_right,
    finish_causal hA hcd D he hz,
    finish_causal hA hcd D (earlier_of_last (m.early_last hB hcd hp mask)) hz,
    finish_causal hA hcd D (earlier_of_last (m.middle_last hB hp mask)) hz,
    add_zero, add_zero, add_zero, overlap_sum_right]
  apply Finset.sum_eq_zero
  intro u hu
  exact Base.before_last (sector_mono (fun _ h j _ => h j (Nat.zero_le _)) hz)
    (m.final_last hB hp A mask D u hu)

variable [NeZero k]

theorem middle_finish (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hv : v ∈ sector C R (b.before 0)) :
    weight (finishPairs C B A c d D (m.middle mask)) ≤
      1024 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^5 * weight v := by
  refine (A.G.close_sum A.V c d hcd hA hD (m.middle_last hB hz mask) hBA).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (A.count_le hkn) (by positivity))
    (m.middle_bound hB hcd hp hz mask hv) (weight_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

theorem early_finish (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) :
    weight (finishPairs C B A c d D (m.early mask)) ≤
      8192 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^4 * weight v := by
  refine (A.G.close_sum A.V c d hcd hA hD (m.early_last hB hcd hz mask) hBA).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (A.count_le hkn) (by positivity))
    (m.early_bound hkn hB hcd hp hz mask) (weight_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

/-- A.S5.2, directional estimate. The schedule length n counts both labels. -/
theorem directional (hk : k^2 ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hv : v ∈ sector C R (b.before 0)) :
    weight (m.total A mask D) ≤
      512^2 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^4 * weight v := by
  have hkn := le_trans (show k ≤ k^2 by nlinarith [NeZero.pos k]) hk
  have h₁ := m.final_bound hkn hB hA hBA hcd hp hz mask hD hv
  have h₂ := m.middle_finish hkn hB hA hBA hcd hp hz mask hD hv
  have h₃ := m.early_finish hkn hB hA hBA hcd hp hz mask hD
  have h₄ := m.same_finish hk hB hA hcd hp hz mask hD
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_pow_le k) (pow_nonneg (Nat.cast_nonneg n) 3))
    (weight_nonneg v)
  have h₆ := mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)
    (show (0 : ℝ) ≤ ((k : ℝ)⁻¹)^4 by positivity)) (weight_nonneg v)
  rw [m.total_eq hBA]
  refine (weight_four _ _ _ _).trans ?_
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
