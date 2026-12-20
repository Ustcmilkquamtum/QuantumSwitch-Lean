import Accuracy.Score.Kernel

/-! # Uniform sums over histories of possibly different degrees -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Gaussian Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem smooth_sum {f : J → Response I} {s : Finset J} (h : ∀ j ∈ s, Smooth (f j)) :
    Smooth (fun y => ∑ j ∈ s, f j y) := by
  intro a b
  simp only [Matrix.sum_apply]
  exact ContDiff.sum fun j hj => (h j hj) a b

theorem score_sum {f : J → Response I} {s : Finset J} (h : ∀ j ∈ s, Smooth (f j)) (x : Raw I) :
    score (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, score (f j) x := by
  have he : divergence (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, divergence (f j) x := by
    simp only [divergence, Matrix.sum_apply]
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact wir_sum i s (fun j hj => ((h j hj) i.2 i.1).differentiable (by simp) _)
  simp only [score, he, Complex.re_sum, Finset.sum_div]

theorem center_finset (s : Finset J) (M : J → CMatrix I) :
    center (∑ j ∈ s, M j) = ∑ j ∈ s, center (M j) := by
  simp only [center, scalar, Matrix.trace_sum, Finset.sum_div, Finset.sum_smul,
    Finset.sum_sub_distrib]

theorem centered_smooth_sum {f : J → Response I} {s : Finset J}
    (h : ∀ j ∈ s, Smooth (fun y => center (f j y))) :
    Smooth (fun y => center (∑ j ∈ s, f j y)) := by
  simp only [center_finset]
  exact smooth_sum h

theorem centered_score_sum {f : J → Response I} {s : Finset J} {x : Raw I} {b : ℝ}
    (h : ∀ j ∈ s, Smooth (fun y => center (f j y)))
    (hb : ∀ j ∈ s, score (fun y => center (f j y)) x ≤ b * (f j x).trace.re) :
    score (fun y => center (∑ j ∈ s, f j y)) x ≤ b * (∑ j ∈ s, f j x).trace.re := by
  simp only [center_finset, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  rw [score_sum (f := fun j y => center (f j y)) h]
  exact Finset.sum_le_sum hb

def scoreCost (I : Type) [Fintype I] (α p : ℝ) (ℓ : ℕ) : ℝ :=
  p / 2 * (α / p + 2 * ℓ / (Fintype.card I : ℝ)^2)

theorem scoreCost_nonneg (I : Type) [Fintype I] {α p : ℝ} (ha : 0 ≤ α) (hp : 0 ≤ p) (ℓ : ℕ) :
    0 ≤ scoreCost I α p ℓ := by unfold scoreCost; positivity

theorem kernel_uniform [Nonempty I] {m q ℓ : ℕ} {H : Coeff I m q} {α p : ℝ}
    (hH : low α (Γ I m) * H = H) (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hℓ : q ≤ ℓ) {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    score (fun y => center (kernel H p y)) x ≤
      scoreCost I α p ℓ * (kernel H p x).trace.re := by
  refine (kernel_bound hH ha hp hq hx).trans
    (mul_le_mul_of_nonneg_right ?_ (kernel_nonneg H hp hq hx))
  unfold scoreCost
  gcongr

end QuantumSwitch.Accuracy.Score
