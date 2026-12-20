import Accuracy.Lower.Frame.DoubleCross
import Accuracy.Lower.Frame.DyadicClose

/-!
# Equal-slot interval bound and closing estimate
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate

theorem interval_weight {n : ℕ} {U : Type} [Fintype U]
    (I : Finset (Fin n)) (w : Fin n → U → ℂ)
    {a b : ℝ} (hb : 0 ≤ b)
    (hdiag : ∀ s ∈ I, weight (w s) ≤ a)
    (hpair : ∀ s ∈ I, ∀ u ∈ I, s < u → (overlap (w u) (w s)).re ≤ b) :
    weight (∑ s ∈ I, w s) ≤ I.card * (a + I.card * b) := by
  have he (s : Fin n) (hs : s ∈ I) (u : Fin n) (hu : u ∈ I) :
      (overlap (w s) (w u)).re ≤ (if s = u then a else 0) + b := by
    rcases lt_trichotomy s u with h | h | h
    · rw [ite_eq_right (ne_of_lt h), zero_add, overlap_flip (w u) (w s), Complex.conj_re]
      exact hpair s hs u hu h
    · subst u
      rw [ite_eq_left rfl, overlap_self, Complex.ofReal_re]
      exact (hdiag s hs).trans (le_add_of_nonneg_right hb)
    · rw [ite_eq_right (ne_of_gt h), zero_add]
      exact hpair u hu s hs h
  have hz : weight (∑ s ∈ I, w s) =
      ∑ s ∈ I, ∑ u ∈ I, (overlap (w s) (w u)).re := by
    rw [Finset.sum_comm]
    simpa only [Complex.ofReal_re, overlap_sum_left, overlap_sum_right, Complex.re_sum] using
      congrArg Complex.re (overlap_self (∑ s ∈ I, w s)).symm
  rw [hz]
  calc
    _ ≤ ∑ _ ∈ I, (a + I.card * b) := by
      apply Finset.sum_le_sum
      intro s hs
      refine (Finset.sum_le_sum (he s hs)).trans (le_of_eq ?_)
      simp [Finset.sum_add_distrib, hs]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R S : Type} [DecidableEq R] [Fintype R]
  [DecidableEq S] [Fintype S]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}
  {D : Matrix (S × Fin k) (R × Fin k) ℂ}

namespace Motion

variable [NeZero k] (m : Motion b B c d P v)

theorem same_interval (hB : B.Fits b) (hp : Bound 1 P) (hz : B.G.face c d * P = 0)
    (mask : Finset (Pair k)) (I : Finset (Fin n)) (hI : I ⊆ B.slots) :
    weight (∑ s ∈ I, m.same mask s) ≤ 16 * weight v * I.card * (I.card + (k : ℝ)) := by
  refine (interval_weight I (m.same mask)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (weight_nonneg v))
    (fun s hs => m.same_bound hp mask s (hI hs))
    (fun _ hs _ hu h => m.same_cross hB hp hz (hI hs) (hI hu) h mask)).trans ?_
  have he := mul_nonneg (sq_nonneg (I.card : ℝ)) (weight_nonneg v)
  linarith only [he]

theorem same_finish (hk : k^2 ≤ n) (hB : B.Fits b) (hA : A.Fits b) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) :
    weight (finishPairs C B A c d D (m.same mask)) ≤
      24576 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^4 * weight v := by
  have he : Earlier b B (m.same mask) :=
    fun _ hs _ hst => m.same_before hB hz mask hs hst
  exact (dyadic_close hk hA hcd hD he (mul_nonneg (by norm_num) (weight_nonneg _))
    (m.same_interval hB hp hz mask)).trans (le_of_eq (by ring))

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
