import Accuracy.Optimal.Shared.Calibration.Residual

/-! # Decay of the simultaneous update on future thin input subspaces -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {t c δ : ℝ} {A : CMatrix (Pair k)} {p : Orient (Pair k) n}
  {E H : Fin n → CMatrix (Pair k)}

theorem Pick.sweep_range (h : Pick A E H c t) (p : Orient (Pair k) n) :
    A * sweep p H = sweep p H := by
  simp only [sweep,Finset.mul_sum,← Matrix.mul_assoc,h.fixed]

theorem Pick.sweep_size [NeZero k] (h : Pick A E H c t) (p : Orient (Pair k) n) :
    hs (sweep p H) ≤ n*t :=
  hs_uniform _ fun i => (hs_mul_right _ _).trans ((mul_le_of_le_one_right
    (hs_nonneg _) (rotation_norm _)).trans (h.size i))

theorem Pick.transition (h : Pick A E H c t)
    (hp : SpreadOut ⌊c*k⌋₊ δ p) {i d : Fin n} (hid : i ≠ d)
    {Q : CMatrix (Fin k)} (hq : IsStarProjection Q) (hr : Q.rank ≤ ⌊c*k⌋₊) :
    hs (H i * relative p i d * flank false Q) ≤ t*δ := by
  obtain ⟨R,hR,hm,he⟩ := h.thin i
  have hb := hp i d hid false false R Q hR hq hm hr
  have hi := (hs_mul_right (H i) _).trans
    (mul_le_mul (h.size i) hb (norm_nonneg _) ((hs_nonneg _).trans (h.size i)))
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,he] at hi

theorem Pick.next [NeZero k] (h : Pick A E H c t) (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (hsmall : n*δ ≤ 1/2) (hp : SpreadOut ⌊c*k⌋₊ δ p) :
    Residual A (offSum p H) c (t/2) := by
  constructor
  · intro d
    rw [offSum,Matrix.mul_neg,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split
    · rw [Matrix.mul_zero]
    rw [← Matrix.mul_assoc,h.fixed]
  · intro d
    rw [offSum,hs_neg]
    refine (hs_uniform _ (t:=t) ?_).trans_eq (by ring)
    intro i
    split
    · simpa [hs] using ht
    exact (hs_mul_right _ _).trans ((mul_le_of_le_one_right (hs_nonneg _)
      (relative_norm _ _ _)).trans (h.size i))
  intro d Q hq hr
  rw [offSum,Matrix.neg_mul,hs_neg,Finset.sum_mul]
  refine (hs_uniform _ (t:=t*δ) ?_).trans ?_
  · intro i
    split
    · rw [Matrix.zero_mul,hs,map_zero,norm_zero]
      exact mul_nonneg ht hδ
    · exact h.transition hp (by assumption) hq hr
  nlinarith [mul_le_mul_of_nonneg_right hsmall ht]

theorem sweep_rounds [NeZero k] [NeZero n] (hc : 0 < c)
    (hδ : 0 ≤ δ) (hsmall : n*δ ≤ 1/2) (hp : SpreadOut ⌊c*k⌋₊ δ p)
    (j : ℕ) (he : Residual A E c t) (ht : 0 < t) :
    ∃ B, A*B = B ∧ hs B ≤ 2*n*t ∧
      ∀ d, CubeBound (E d - B*(p d).valᴴ) ((4*n*t / Real.sqrt c)/Real.sqrt k + 2*n*t*step j) := by
  induction j generalizing E t with
  | zero =>
    refine ⟨0,Matrix.mul_zero _,by rw [hs,map_zero,norm_zero]; positivity,?_⟩
    intro d
    rw [Matrix.zero_mul,sub_zero,step_zero,mul_one]
    exact CubeBound.op (((op_le_hs _).trans (he.size d)).trans
      (le_add_of_nonneg_left (by positivity)))
  | succ j ih =>
    obtain ⟨H,hh⟩ := he.pick hc ht
    obtain ⟨B,hB,hb,hd⟩ := ih (hh.next ht.le hδ hsmall hp) (by positivity)
    refine ⟨sweep p H+B,by rw [Matrix.mul_add,hh.sweep_range,hB],?_,?_⟩
    · exact (hs_triangle _ _).trans ((add_le_add (hh.sweep_size _) hb).trans_eq (by ring))
    intro d
    rw [Matrix.add_mul,sweep_error,show E d - (H d - offSum p H d + B * (p d).valᴴ) =
      E d - H d + (offSum p H d - B * (p d).valᴴ) by abel]
    exact ((hh.rest d).add (hd d)).mono (le_of_eq (by rw [step_succ]; ring))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
