import Accuracy.Optimal.Moderate.FailedCoordinate
import Accuracy.Optimal.Precision.Carrier

/-! # Rectangle estimates for a history-dependent projector -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n k g h : ℕ} [NeZero k] {G : Type} [Fintype G] {a : ℝ}
    {P : CMatrix (Fin k)} {I J : Finset (Fin n)} {v : Wave n (Fin k) G}

def projectedOn (P : CMatrix (Fin k)) (I : Finset (Fin n)) (v : Wave n (Fin k) G) : Prop :=
  ∀ i ∈ I, (site (stored i)).act P v = v

omit [NeZero k] in
theorem triple_bound (t s : Fin n) (v : Wave n (Fin k) G) :
    weight (triple t s v) ≤ weight v := by
  exact ((link_projector (show ref ≠ stored t by simp [ref,stored])).bound _).trans
    (((link_projector (show half t ≠ stored s by simp [half,stored])).bound _).trans
      ((link_projector (show half s ≠ target by simp [half,target])).bound _))

omit [NeZero k] in
theorem rectangle_crude (I J : Finset (Fin n)) (v : Wave n (Fin k) G) :
    rectangle I J v ≤ (n : ℝ)^2 * weight v := by
  refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum
    fun t _ => triple_bound t s v).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,pow_two,← mul_assoc]
  have hi : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hj : J.card ≤ n := by simpa using Finset.card_le_univ J
  have := weight_nonneg v
  gcongr

omit [NeZero k] in
theorem score_nonneg (ha : 0 ≤ a) (I J : Finset (Fin n)) (h g : ℕ) (v : Wave n (Fin k) G) :
    0 ≤ scoreCost k n g a (weight v) (yLoss J g v) (xyLoss I h v) := by
  have hw := weight_nonneg v
  have hy : 0 ≤ yLoss J g v := weight_nonneg _
  have hz : 0 ≤ xyLoss I h v := weight_nonneg _
  unfold scoreCost
  positivity

theorem projected_cost (hd : Disjoint I J) (hh : 0 < h) (hg : 0 < g)
    (hp : IsStarProjection P) (hr : ((k : ℝ) * P.rank + h) / (k : ℝ)^2 ≤ a)
    (hs : projectedOn P I v ∨ projectedOn P J v) :
    rectangle I J v ≤ scoreCost k n g a (weight v) (yLoss J g v) (xyLoss I h v) := by
  let V := Precision.Carrier.ofProjection hp
  have hd' := rank_of_isometry V.iso V.image
  by_cases he : Nonempty V.space
  · apply supported_cost hd hh hg
    refine ⟨V.space,inferInstance,inferInstance,he,V.put,V.iso,?_,?_⟩
    · rwa [← hd']
    · simpa only [supported,V.image,projectedOn] using hs
  · have : IsEmpty V.space := not_nonempty_iff.mp he
    have hz : P = 0 := by
      rw [← V.image]
      ext i j
      simp [Matrix.mul_apply]
    have ha : 0 ≤ a := le_trans (by positivity) hr
    refine le_trans ?_ (score_nonneg ha I J h g v)
    by_cases hi : I.Nonempty
    · by_cases hj : J.Nonempty
      · have hw : v = 0 := by
          obtain ⟨i,hu⟩ : ∃ i, (site (stored i)).act P v = v := by
            rcases hs with h | h
            · exact hi.imp h
            · exact hj.imp h
          rw [← hu,hz]
          funext z
          simp [Block.act_apply]
        simp [hw,rectangle,triple]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hj,rectangle]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hi,rectangle]


end QuantumSwitch.Accuracy.Optimal.Moderate
