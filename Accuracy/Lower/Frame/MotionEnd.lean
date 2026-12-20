import Accuracy.Lower.Frame.Motion
import Accuracy.Lower.Frame.OrderedUnits

/-!
# Differentiating after one or both marked calls

When a differentiated occurrence comes after the earlier transfer,
both operations can be read on the original and differentiated
histories at once. The row estimate then contracts all directions
without a triangle-inequality loss.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R S : Type} [DecidableEq R] [Fintype R]
  [DecidableEq S] [Fintype S]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}
  {u : Fin n} {D : Matrix (S × Fin k) (R × Fin k) ℂ}

namespace Motion

variable (m : Motion b B c d P v)

theorem prior_step (hu : u ∈ B.slots) (mask : Finset (Pair k)) (l : Pair k)
    (t : Fin n) (ht : t ≤ u) :
    (prior B.slots (B.first c d mask (withUnit R l) (m.resp u l)) t,
      prior B.slots (B.first c d mask (withUnit R l) v) t) ∈
      replacement C (Block k R) b u (B.G.vary B.V c d P l) := by
  rw [prior, prior, pair_sum]
  apply Submodule.sum_mem
  intro s hs
  exact replacement_touch (m.step u hu l) (lt_of_lt_of_le (Finset.mem_filter.mp hs).2 ht) _

theorem cut_step (hu : u ∈ B.slots) (A : Location k n) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (l : Pair k) :
    (B.ordered (A.cut u) c d mask (withUnit R l) D (m.resp u l),
      B.ordered (A.cut u) c d mask (withUnit R l) D v) ∈
      replacement C S b u (B.G.vary B.V c d P l) := by
  rw [Location.ordered, Location.ordered, pair_sum]
  apply Submodule.sum_mem
  intro t ht
  have htu : t < u := (Finset.mem_filter.mp ht).2
  exact replacement_touch (m.prior_step hu mask l t htu.le) htu _

/-- The differentiated occurrence is between the two transfers. -/
def middle (mask : Finset (Pair k)) (u : Fin n) : Space C (Private k) (Block k R) → ℂ :=
  (k : ℂ)⁻¹ • ∑ l, prior B.slots (B.first c d mask (withUnit R l) (m.resp u l)) u

/-- The differentiated occurrence is the last change. -/
def finalChange (A : Location k n) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (u : Fin n) : Space C (Private k) S → ℂ :=
  (k : ℂ)⁻¹ • ∑ l, B.ordered (A.cut u) c d mask (withUnit R l) D (m.resp u l)

theorem middle_last (hB : B.Fits b) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (u : Fin n) (hu : u ∈ B.slots) :
    m.middle mask u ∈ sector C (Block k R) (b.last u) := by
  unfold middle
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro l _
  refine replacement_last (m.prior_step hu mask l u le_rfl) ?_
  rw [hB u hu]
  exact B.G.horizontal B.V c d hz l

theorem final_last (hB : B.Fits b) (hz : B.G.face c d * P = 0)
    (A : Location k n) (mask : Finset (Pair k)) (D : Matrix (S × Fin k) (R × Fin k) ℂ)
    (u : Fin n) (hu : u ∈ B.slots) :
    m.finalChange A mask D u ∈ sector C S (b.last u) := by
  unfold finalChange
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro l _
  refine replacement_last (m.cut_step hu A mask D l) ?_
  rw [hB u hu]
  exact B.G.horizontal B.V c d hz l

theorem middle_bound [NeZero k] (hB : B.Fits b) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (hv : v ∈ sector C R (b.before 0)) :
    weight (∑ u ∈ B.slots, m.middle mask u) ≤
      16 * (n : ℝ)^2 * (k : ℝ)⁻¹ * weight v := by
  rw [Base.sum_last _ _ (m.middle_last hB hz mask)]
  have he (u : Fin n) (hu : u ∈ B.slots) :
      weight (m.middle mask u) ≤ 16 * n * (k : ℝ)⁻¹ * weight v := by
    rw [middle, weight_scale, norm_inv, Complex.norm_natCast]
    have h := row_estimate (B.G.row_bound B.V c d hp) (fun l => m.prior_step hu mask l u le_rfl)
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (Location.prefix_units hB hcd mask hv u) (by positivity))) (by positivity)).trans
      (le_of_eq ?_)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right B.card_le (mul_nonneg (by positivity)
    (weight_nonneg _))).trans (le_of_eq (by ring))

theorem final_bound [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hv : v ∈ sector C R (b.before 0)) :
    weight (∑ u ∈ B.slots, m.finalChange A mask D u) ≤
      1024 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^5 * weight v := by
  rw [Base.sum_last _ _ (m.final_last hB hz A mask D)]
  have he (u : Fin n) (hu : u ∈ B.slots) :
      weight (m.finalChange A mask D u) ≤ 1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^5 * weight v := by
    rw [finalChange, weight_scale, norm_inv, Complex.norm_natCast]
    have h := row_estimate (B.G.row_bound B.V c d hp) (m.cut_step hu A mask D)
    have hd : Disjoint B.slots (A.cut u).slots :=
      hBA.mono_right (Finset.filter_subset _ _)
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (Location.ordered_units hkn hB (hA.cut u) hd hcd mask hD hv) (by positivity)))
      (by positivity)).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right B.card_le (mul_nonneg (by positivity)
    (weight_nonneg _))).trans (le_of_eq (by ring))

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
