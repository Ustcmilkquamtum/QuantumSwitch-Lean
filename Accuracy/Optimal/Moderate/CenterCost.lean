import Accuracy.Optimal.Moderate.LineCost

/-! # Summing the single and double centering corrections -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {k n a b g h : ℕ} {G : Type} [Fintype G] {s t : Fin n}
  {I J X Y : Finset (Fin n)}

def centerCost (k n a b g : ℕ) (w xt xs y : ℝ) :=
  lineCost k n b (lineCost k n a w xt) (n * xs) +
  lineCost k n g (lineCost k n a w xt) (n * y)

theorem centerCost_mono {w x z y w' x' z' y' : ℝ}
    (hw : w ≤ w') (hx : x ≤ x') (hz : z ≤ z') (hy : y ≤ y') :
    centerCost k n a b g w x z y ≤ centerCost k n a b g w' x' z' y' :=
  add_le_add (lineCost_mono (lineCost_mono hw hx) (mul_le_mul_of_nonneg_left hz (by positivity)))
    (lineCost_mono (lineCost_mono hw hx) (mul_le_mul_of_nonneg_left hy (by positivity)))

theorem centerCost_sum {L : Type} [Fintype L] (k n a b g : ℕ) (w x z y : L → ℝ) :
    (∑ i, centerCost k n a b g (w i) (x i) (z i) (y i)) =
      centerCost k n a b g (∑ i, w i) (∑ i, x i) (∑ i, z i) (∑ i, y i) := by
  simp only [centerCost,lineCost,← Finset.mul_sum,Finset.sum_add_distrib]

theorem lineCost_total {I : Finset (Fin n)} {f : Fin n → ℝ} {w z : ℝ}
    (hw : ∑ t ∈ I, f t ≤ w) (hz : 0 ≤ z) :
    ∑ t ∈ I, lineCost k n a (f t) z ≤ lineCost k n a w (n*z) := by
  have he : ∑ t ∈ I, lineCost k n a (f t) z =
      lineCost k n a (∑ t ∈ I, f t) (I.card*z) := by
    simp only [lineCost,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [he]
  exact lineCost_mono hw (mul_le_mul_of_nonneg_right (card_budget I) hz)

variable [NeZero k]

theorem correction_row (ht : t ∉ J) (hb : 0 < b) (hg : 0 < g) (u : Wave n (Fin k) G) :
    ∑ s ∈ J, correction t s u ≤
      lineCost k n b (weight (top t u)) (xLoss J b u) +
      lineCost k n g (weight (top t u)) (yLoss J g u) := by
  unfold correction
  rw [Finset.sum_add_distrib]
  exact add_le_add ((x_line J hb (z := half t) (by simp [xs,stored,half]) (top t u)).trans
      (lineCost_mono le_rfl (xLoss_top ht b u)))
    ((y_line J hg (top t u)).trans (lineCost_mono le_rfl (yLoss_top t J g u)))

theorem corrections (hd : Disjoint I J) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (u : Wave n (Fin k) G) :
    ∑ s ∈ J, ∑ t ∈ I, correction t s u ≤
      centerCost k n a b g (weight u) (xLoss I a u) (xLoss J b u) (yLoss J g u) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun t ht =>
    correction_row (Finset.disjoint_left.mp hd ht) hb hg u)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (lineCost_total (top_line I ha u) (weight_nonneg _))
    (lineCost_total (top_line I ha u) (weight_nonneg _))

theorem double_correction (I J : Finset (Fin n)) (ha : 0 < a) (u : Wave n (Fin k) G) :
    ∑ _s ∈ J, ∑ t ∈ I, weight (top t u) ≤
      n * lineCost k n a (weight u) (xLoss I a u) := by
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul (card_budget J) (top_line I ha u)
    (Finset.sum_nonneg fun _ _ => weight_nonneg _) (by positivity)


end QuantumSwitch.Accuracy.Optimal.Moderate
