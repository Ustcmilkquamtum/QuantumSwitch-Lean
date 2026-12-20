import Accuracy.Lower.Frame.Dyadic
import Accuracy.Lower.Frame.MotionSort

/-!
# Closing the equal-slot terms by dyadic bisection

A term at s need only be an earlier change relative to t. No
orthogonality among the s positions is assumed. The input to many
last tests is the sum over one common left interval.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R S : Type} [DecidableEq R] [Fintype R]
  [DecidableEq S] [Fintype S] {B A : Location k n} {c d : Bit}
  {D : Matrix (S × Fin k) (R × Fin k) ℂ}
  {w : Fin n → Space C (Private k) (Block k R) → ℂ}

theorem common_close [NeZero k] (hA : A.Fits b)
    (c d : Bit) (hD : Bound (k : ℝ)⁻¹ (side D))
    {I : Finset (Fin n)} (hI : I ⊆ A.slots)
    {z : Space C (Private k) (Block k R) → ℂ}
    (hz : ∀ t ∈ I, z ∈ sector C (Block k R) (b.before t.val)) :
    ∑ t ∈ I, weight (touch C t (A.G.closing c d D) z) ≤
      32 * ((k : ℝ)⁻¹)^3 * countFactor k I * weight z := by
  refine (Finset.sum_le_sum (s := I) fun t ht =>
    A.G.closing_fresh A.V c d (hA t (hI ht)) hD (hz t ht)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h₁ := A.G.test_sum d false (byBlock_bound hD) I z
  have h₂ := A.G.test_sum d true (bell_test_bound k R) I z
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ)⁻¹)^3)).trans (le_of_eq (by ring))

def Earlier (b : Base (Wire k) (Private k) n) (B : Location k n)
    (w : Fin n → Space C (Private k) (Block k R) → ℂ) :=
  ∀ s ∈ B.slots, ∀ t : Fin n, s < t → w s ∈ sector C (Block k R) (b.before t.val)

theorem finish_last (hA : A.Fits b) (hcd : c ≠ d)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (hw : Earlier b B w)
    (t : Fin n) (ht : t ∈ A.slots) :
    touch C t (A.G.closing c d D) (prior B.slots w t) ∈ sector C S (b.last t) := by
  refine A.G.directed_last A.V c d hcd (hA t ht) (closeRaw D) ?_
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨hi,hst⟩ := Finset.mem_filter.mp hs
  exact hw s hi t hst

theorem dyadic_close [NeZero k] (hk : k^2 ≤ n) (hA : A.Fits b) (hcd : c ≠ d)
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hw : Earlier b B w)
    {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ I ⊆ B.slots, weight (∑ s ∈ I, w s) ≤ a * I.card * (I.card + (k : ℝ))) :
    weight (finishPairs C B A c d D w) ≤
      1536 * a * (n : ℝ)^3 * ((k : ℝ)⁻¹)^4 := by
  rw [finishPairs, Base.sum_last _ _ (finish_last hA hcd D hw)]
  have hn := lt_of_lt_of_le (show 0 < k^2 from pow_pos (NeZero.pos k) _) hk
  refine (dyadic (I := B.slots) (J := A.slots)
    (L := fun t => touch C t (A.G.closing c d D)) (v := w)
    (by positivity : 0 ≤ 32 * ((k : ℝ)⁻¹)^4 * a) hn hk ?_).trans (le_of_eq (by ring))
  intro r m
  let I := window B.slots r m
  let J := window A.slots (r+m) m
  have hz (t : Fin n) (ht : t ∈ J) :
      (∑ s ∈ I, w s) ∈ sector C (Block k R) (b.before t.val) := by
    apply Submodule.sum_mem
    intro s hs
    exact hw s (mem_window.mp hs).1 t
      (show s.val < t.val from lt_of_lt_of_le (mem_window.mp hs).2.2 (mem_window.mp ht).2.1)
  refine (common_close hA c d hD (window_subset _ _ _) hz).trans ?_
  have hI : (I.card : ℝ) ≤ m := by exact_mod_cast window_card B.slots r m
  have hJ : (J.card : ℝ) ≤ m := by exact_mod_cast window_card A.slots (r+m) m
  have hw' := (hi I (window_subset _ _ _)).trans
    (show a * I.card * (I.card + (k : ℝ)) ≤ a * m * (m + (k : ℝ)) by gcongr)
  have hc : countFactor k J ≤ 1 + m / (k : ℝ) := by unfold countFactor; gcongr
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hw'
    (weight_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

end QuantumSwitch.Accuracy.Lower.Frame
