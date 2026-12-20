import Accuracy.Score.Family

/-! # Summing the projection loss and the centered high-erasure tail -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def lossBound (p z α β : ℝ) := 2 * (β / α * (3*p + p*2) + z)

def changeBound (p z α β : ℝ) :=
  2 * Real.sqrt (3*p) * Real.sqrt (lossBound p z α β) + lossBound p z α β

def errorBound (I : Type) [Fintype I] (ℓ : ℕ) (p z α β : ℝ) :=
  2 * changeBound p z α β + z + (6*p + 4*ℓ*p / (β * (Fintype.card I : ℝ)^2)) * (4*p)

namespace Family
variable {D : Family I} {K L : CMatrix I} {p w z α β : ℝ} {ℓ : ℕ} {W : D.Weights}

def before (D : Family I) (β : ℝ) (K L : CMatrix I) :=
  ∑ j ∈ D.short β, partialTraceB (D.record K L j)

namespace Approx

theorem loss (h : D.Approx K L p w z ℓ W) (ht : Test p K L)
    (hp : 0 < p) (ha : 0 < α) (hb : 0 < β) :
    ∑ j ∈ D.short β, (D.removed α K L j).trace.re ≤ lossBound p z α β := by
  refine (Finset.sum_le_sum (fun j hj =>
    lost ht hp ha ((D.short_iff).mp hj) (D.F j) (h.positive j))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (h.mass_short β) (mul_le_mul_of_nonneg_left (h.weights_short β) hp.le))
    (by positivity)) (h.error_short β)) (by norm_num)

theorem change (h : D.Approx K L p w z ℓ W) (ht : Test p K L)
    (hp : 0 < p) (ha : 0 < α) (hb : 0 < β) :
    ∑ j ∈ D.short β, traceNorm (D.record K L j - D.passed α K L j) ≤ changeBound p z α β := by
  refine (Finset.sum_le_sum (fun j _ => change_norm (D.F j) K L α)).trans ?_
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hl := h.loss ht hp ha hb
  have hs := Real.sum_sqrt_mul_sqrt_le (D.short β)
    (fun j => (Complex.nonneg_iff.mp (failure_nonneg (D.F j) K L).posSemidef.trace_nonneg).1)
    (fun j => (Complex.nonneg_iff.mp (failure_nonneg (project α (D.F j)) K L).posSemidef.trace_nonneg).1)
  rw [changeBound, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hs.trans ?_) (by norm_num)) hl
  exact mul_le_mul (Real.sqrt_le_sqrt (h.mass_short β)) (Real.sqrt_le_sqrt hl)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem projected_mass (h : D.Approx K L p w z ℓ W) (ht : Test p K L)
    (hp : 0 < p) (ha : 0 < α) (hb : 0 < β) :
    (D.projected α β K L).trace.re ≤ 3*p + changeBound p z α β := by
  rw [projected_trace]
  refine le_trans ?_ (add_le_add (h.mass_short β) (h.change ht hp ha hb))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have he := abs_le.mp (abs_real_trace_le (D.record K L j - D.passed α K L j))
  rw [Matrix.trace_sub, Complex.sub_re] at he
  linarith

omit [Nonempty I] in
theorem centered_before (h : D.Approx K L p w z ℓ W) (β : ℝ) :
    traceNorm (center (D.before β K L) - prediction (∑ j ∈ D.short β, (W j).trace.re) L) ≤ z := by
  rw [before, center_finset, prediction_eq, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans
    ((Finset.sum_le_sum ?_).trans (h.error_short β))
  intro j _
  have ht := traceNorm_partialTraceB_le_matrix (excess L (D.record K L j) (W j))
  rwa [excess_marginal _ _ (h.positive j), prediction_eq] at ht

theorem centered_change (h : D.Approx K L p w z ℓ W) (ht : Test p K L)
    (hp : 0 < p) (ha : 0 < α) (hb : 0 < β) :
    traceNorm (center (D.projected α β K L) - center (D.before β K L)) ≤
      2 * changeBound p z α β := by
  rw [distance_rev, ← center_sub]
  refine (center_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [before, projected, ← Finset.sum_sub_distrib]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans
    ((Finset.sum_le_sum ?_).trans (h.change ht hp ha hb))
  intro j _
  rw [← partialTraceB_sub]
  exact traceNorm_partialTraceB_le_matrix _

theorem projected_error (h : D.Approx K L p w z ℓ W) (ht : Test p K L)
    (hp : 0 < p) (ha : 0 < α) (hb : 0 < β) :
    traceNorm (center (D.projected α β K L) - prediction w L) ≤ errorBound I ℓ p z α β := by
  let a := ∑ j ∈ D.short β, (W j).trace.re
  have hd := (prediction_distance ht a w).trans
    (mul_le_mul_of_nonneg_right (h.close_short hb) (by positivity))
  rw [show center (D.projected α β K L) - prediction w L =
      (center (D.projected α β K L) - center (D.before β K L) +
      (center (D.before β K L) - prediction a L)) +
      (prediction a L - prediction w L) by abel]
  exact (traceNorm_add_le ..).trans (add_le_add
    ((traceNorm_add_le ..).trans
      (add_le_add (h.centered_change ht hp ha hb) (h.centered_before β))) hd)

end Approx

theorem score_obstruction (D : Family I) (hp : 0 < p) (hq : p ≤ 1/4) (ha : 0 < α) (hb : 0 < β)
    (hz : 0 ≤ z) (hlen : ∀ j, D.q j ≤ ℓ)
    (h : ∀ K L, Test p K L → ∃ W, D.Approx K L p w z ℓ W) :
    w * p / 2 * (1 - 1 / (Fintype.card I : ℝ)^2) ≤
      scoreCost I α p ℓ * (3*p + changeBound p z α β) + 1024 * errorBound I ℓ p z α β := by
  have he : 0 ≤ errorBound I ℓ p z α β := by
    unfold errorBound changeBound lossBound
    positivity
  refine obstruction (m := fun jb : Σ j, D.B j => D.m jb.1) (q := fun jb => D.q jb.1)
    (D.surviving α) (D.indices β) ha.le hp hq he
    (fun jb _ => keep_low _ _ _) (fun jb _ => hlen jb.1) ?_ ?_
  · intro K L ht
    rw [D.physical_eq]
    exact (h K L ht).choose_spec.projected_mass ht hp ha hb
  · intro K L ht
    rw [D.physical_eq]
    exact (h K L ht).choose_spec.projected_error ht hp ha hb

end Family
end QuantumSwitch.Accuracy.Score
