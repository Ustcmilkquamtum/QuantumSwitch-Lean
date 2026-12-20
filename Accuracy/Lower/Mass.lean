import Accuracy.Lower.Cross
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite amplitude estimates

The coordinates already carry every outcome label. We work directly with
finite sums of squared moduli so that disjoint unions of instrument
outcomes can be handled by the trace normalization identity.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower
open QIT Matrix
open scoped ComplexConjugate

variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]

def weight (v : X → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def overlap (u v : X → ℂ) : ℂ := ∑ i, conj (u i) * v i

@[simp] theorem weight_zero : weight (0 : X → ℂ) = 0 := by simp [weight]

theorem weight_nonneg (u : X → ℂ) : 0 ≤ weight u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem overlap_self (u : X → ℂ) : overlap u u = (weight u : ℂ) := by
  simp only [overlap, weight, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem overlap_bound (u v : X → ℂ) :
    ‖overlap u v‖ ≤ Real.sqrt (weight u) * Real.sqrt (weight v) := by
  unfold overlap weight
  refine (norm_sum_le _ _).trans ?_
  simpa [norm_mul] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)

theorem overlap_le {u v : X → ℂ} {a b : ℝ} (hu : weight u ≤ a) (hv : weight v ≤ b) :
    ‖overlap u v‖ ≤ Real.sqrt a * Real.sqrt b :=
  (overlap_bound u v).trans <| mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem overlap_sub_left (u v w : X → ℂ) :
    overlap (u - v) w = overlap u w - overlap v w := by
  simp [overlap, sub_mul, Finset.sum_sub_distrib]

theorem overlap_sub_right (u v w : X → ℂ) :
    overlap u (v - w) = overlap u v - overlap u w := by
  simp [overlap, mul_sub, Finset.sum_sub_distrib]

theorem overlap_smul_left (z : ℂ) (u v : X → ℂ) :
    overlap (z • u) v = conj z * overlap u v := by
  simp [overlap, Finset.mul_sum, mul_assoc]

theorem overlap_smul_right (z : ℂ) (u v : X → ℂ) :
    overlap u (z • v) = z * overlap u v := by
  simp [overlap, Finset.mul_sum, mul_left_comm]

theorem weight_outer (u : X → ℂ) :
    (vecMulVec u (star u)).trace = (weight u : ℂ) := by
  rw [← overlap_self]
  simp [trace, overlap, vecMulVec, mul_comm]

theorem weight_map [DecidableEq X] [DecidableEq Y] (U : K → Matrix Y X ℂ) (v : X → ℂ) :
    (MatrixMap.ofKraus U (vecMulVec v (star v))).trace =
      ((∑ k, weight (U k *ᵥ v) : ℝ) : ℂ) := by
  rw [← cross_self, cross_apply, trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, weight_outer]

theorem weight_channel [DecidableEq X] [DecidableEq Y] (U : K → Matrix Y X ℂ)
    {D : Channel X Y} (h : D.map = MatrixMap.ofKraus U) (v : X → ℂ) :
    ∑ k, weight (U k *ᵥ v) = weight v := by
  apply Complex.ofReal_injective
  rw [← weight_map, ← h, D.tracePreserving, weight_outer]

theorem weight_branch {ι : Type} [Fintype ι] {A : Register} {B : ι → Register}
    (M : Instrument A B) (U : ∀ i, A × B i → Matrix (B i) A ℂ)
    (h : ∀ i, M.op i = MatrixMap.ofKraus (U i)) (v : A → ℂ) :
    ∑ i, ∑ k, weight (U i k *ᵥ v) = weight v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← weight_outer, ← M.total]
  exact Finset.sum_congr rfl fun i _ => by rw [h, weight_map]

/-- Four entrywise amplitude estimates give an error bound on the
component orthogonal to the desired tilted vector. -/
theorem residual_weight {x y : X → ℂ} {C z : ℂ} {δ : ℝ} (hz : ‖z‖ ≤ 1)
    (hxx : ‖overlap x x - conj z * z * C‖ ≤ δ)
    (hxy : ‖overlap x y - conj z * C‖ ≤ δ)
    (hyx : ‖overlap y x - z * C‖ ≤ δ)
    (hyy : ‖overlap y y - C‖ ≤ δ) :
    weight (x - z • y) ≤ 4 * δ := by
  have eq : overlap (x - z • y) (x - z • y) =
      ((overlap x x - conj z * z * C) - z * (overlap x y - conj z * C)) -
       conj z * ((overlap y x - z * C) - z * (overlap y y - C)) := by
    rw [overlap_sub_left, overlap_smul_left, overlap_sub_right, overlap_sub_right,
      overlap_smul_right, overlap_smul_right]
    ring
  have bound (a b c : ℂ) (hc : ‖c‖ ≤ 1) (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) :
      ‖a - c * b‖ ≤ 2 * δ := by
    have h := norm_sub_le a (c * b)
    rw [norm_mul] at h
    linarith [mul_le_of_le_one_left (norm_nonneg b) hc]
  have h := norm_sub_le
    ((overlap x x - conj z * z * C) - z * (overlap x y - conj z * C))
    (conj z * ((overlap y x - z * C) - z * (overlap y y - C)))
  rw [← eq, overlap_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _), norm_mul, Complex.norm_conj] at h
  have h₁ := bound _ _ _ hz hxx hxy
  have h₂ := bound _ _ _ hz hyx hyy
  have h₃ := mul_le_of_le_one_left
    (norm_nonneg ((overlap y x - z * C) - z * (overlap y y - C))) hz
  exact h.trans (by linarith)

end QuantumSwitch.Accuracy.Lower
