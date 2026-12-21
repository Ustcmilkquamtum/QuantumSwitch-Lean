import Accuracy.Optimal.Moderate.Polarized
import Accuracy.Optimal.Moderate.XBound

/-! # Estimates for the two single-centering corrections -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {k n a b g h : ℕ} {G : Type} [Fintype G] {s t : Fin n}
  {I J X Y : Finset (Fin n)}


def lineCost (k n a : ℕ) (w z : ℝ) := 2 * ((((k : ℝ) + a)/k) * w + n * z)

theorem lineCost_mono {w z w' z' : ℝ} (hw : w ≤ w') (hz : z ≤ z') :
    lineCost k n a w z ≤ lineCost k n a w' z' :=
  mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hw (by positivity))
    (mul_le_mul_of_nonneg_left hz (by positivity))) (by norm_num)

theorem lineCost_sum {L : Type} [Fintype L] (k n a : ℕ) (w z : L → ℝ) :
    ∑ i, lineCost k n a (w i) (z i) = lineCost k n a (∑ i, w i) (∑ i, z i) := by
  simp only [lineCost,← Finset.mul_sum,Finset.sum_add_distrib]

theorem top_cut {m : ℕ} (e : Fin m ↪ Site n) (hr : ∀ i, e i ≠ ref)
    (hx : ∀ i, e i ≠ stored t) (h : ℕ) (v : Wave n (Fin k) G) :
    weight (top t v - row e h (top t v)) ≤ weight (v - row e h v) := by
  have he : row e h (top t v) = top t (row e h v) := by
    simp only [top,link_eq,map_smul,map_sum,cell_site,row_site e hr,row_site e hx]
  rw [he,← map_sub]
  exact (P_proj t).bound _

theorem xLoss_top (ht : t ∉ J) (h : ℕ) (v : Wave n (Fin k) G) :
    xLoss J h (top t v) ≤ xLoss J h v := by
  have hr (i : Fin J.card) : xs J i ≠ ref := by simp [xs,stored,ref]
  have hx (i : Fin J.card) : xs J i ≠ stored t := by
    have hi : inside J i ≠ t := fun he => ht (he ▸ inside_mem J i)
    simp [xs,stored,hi]
  exact top_cut (xs J) hr hx h v

theorem yLoss_top (t : Fin n) (J : Finset (Fin n)) (h : ℕ) (v : Wave n (Fin k) G) :
    yLoss J h (top t v) ≤ yLoss J h v :=
  top_cut (ys J) (by simp [ys,half,ref]) (by simp [ys,half,stored]) h v

theorem card_budget (I : Finset (Fin n)) : (I.card : ℝ) ≤ n := by
  exact_mod_cast show I.card ≤ n from by simpa using I.card_le_univ

variable [NeZero k]

theorem x_line (I : Finset (Fin n)) (ha : 0 < a)
    {z : Site n} (hz : ∀ i, xs I i ≠ z) (v : Wave n (Fin k) G) :
    ∑ t ∈ I, weight (link z (stored t) v) ≤ lineCost k n a (weight v) (xLoss I a v) := by
  have he : (site z).act ((1 : CMatrix (Fin k)) * (1 : CMatrix (Fin k))ᴴ) v = v := by
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Block.act_one]
  have hx := link_estimate (xs I) hz (iso_id _) ha v he
  simp only [Fintype.card_fin] at hx
  rw [← sum_inside]
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (card_budget I) (weight_nonneg _))) (by norm_num))

theorem top_line (I : Finset (Fin n)) (ha : 0 < a) (v : Wave n (Fin k) G) :
    ∑ t ∈ I, weight (top t v) ≤ lineCost k n a (weight v) (xLoss I a v) :=
  x_line I ha (by simp [xs,stored,ref]) v

theorem y_line (J : Finset (Fin n)) (hg : 0 < g) (v : Wave n (Fin k) G) :
    ∑ s ∈ J, weight (lastTest s v) ≤ lineCost k n g (weight v) (yLoss J g v) := by
  have h := last_bound J hg v
  simp only [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (card_budget J) (weight_nonneg _))) (by norm_num))


end QuantumSwitch.Accuracy.Optimal.Moderate
