import Accuracy.Score.Wirtinger.Ideal
import Accuracy.Score.Physical

/-!
# Exact correspondence with the averaged private-record experiment

The polynomial F below depends only on C. The physical Haar average is
F(Kᴴ K), including the metrics on all private erasures. Its K-score has
the sign and constant in (scorelow).
-/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {m q : ℕ} {K : CMatrix I} {p : ℝ}
  {x : Raw I}

theorem smooth_entries {f : CMatrix I → CMatrix I}
    (h : ∀ i j, ContDiff ℝ 1 (fun X => f X i j)) : ContDiff ℝ 1 f := by
  have ht : ContDiff ℝ 1 (fun X => flat (f X)) := contDiff_pi.mpr fun i => h i.1 i.2
  exact (reshape I).contDiff.comp ht

variable [Nonempty I]

def F (H : Branch I m q) (C : CMatrix I) : CMatrix I :=
  ∑ i, reduction (atom H i) (power m (1 - C)) (power q C)

theorem F_smooth (H : Branch I m q) : ContDiff ℝ 1 (F H) := by
  apply smooth_entries
  intro i j
  simp only [F, Matrix.sum_apply, reduction_entry, power, Words.tensor_entry, Matrix.sub_apply]
  refine ContDiff.sum fun t _ => ContDiff.sum fun a _ => ContDiff.sum fun c _ =>
    ContDiff.sum fun b _ => ContDiff.sum fun d _ => ?_
  exact ((contDiff_const.mul (contDiff_prod fun u _ => (entry (b u) (d u)).contDiff)).mul
    contDiff_const).mul (contDiff_prod fun u _ => contDiff_const.sub
      (entry (c u) (a u)).contDiff)

theorem F_slice (H : Branch I m q) (p : ℝ) : F H ∘ success p = meanResponse H p := by
  funext x
  simp only [Function.comp_apply, F, success, sub_sub_cancel, meanResponse, kernel]

theorem uncentered_smooth (H : Branch I m q) (p : ℝ) : Smooth (F H ∘ success p) := by
  rw [F_slice]
  exact smooth_sum (f := fun i => kernel (atom H i) p) (s := Finset.univ)
    (fun i _ => (kernel_jet (atom H i) p 0).smooth)

theorem physical_F (H : Branch I m q) (K L : CMatrix I) (hL : Lᴴ*L = 1 - gram K) :
    F H (gram K) =
      ∫ U : Matrix.unitaryGroup I ℂ, marginal H (U.valᵀ * K) L ∂unitaryHaarMeasure := by
  rw [marginal_mean, hL]
  rfl

theorem physical_score (H : Branch I m q)
    (hK : gram K = success p x) (hk : IsUnit K) :
    score (fun y => center (meanResponse H p y)) x =
      -(p/2) * (J (F H ∘ gram) K).re := by
  have h := score_relation ((F_smooth H).differentiable (by simp) _)
    (uncentered_smooth H p) hK hk
  rw [← F_slice]
  exact h

theorem physical_low {H : Branch I m q} {α : ℝ} {ℓ : ℕ}
    (hH : low α (Γ I m) * H = H) (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hℓ : q ≤ ℓ) (hx : ‖scaled x‖ ≤ 1/2) (hK : gram K = success p x) (hk : IsUnit K) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * (F H (gram K)).trace.re ≤
      (J (F H ∘ gram) K).re := by
  have h := meanResponse_bound hH ha hp hq hℓ hx
  rw [physical_score H hK hk, scoreCost, ← F_slice, Function.comp_apply, ← hK] at h
  apply le_of_mul_le_mul_left _ (half_pos hp)
  linarith only [h]

end QuantumSwitch.Accuracy.Score.Wirtinger
