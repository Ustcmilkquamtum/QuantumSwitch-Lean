import Accuracy.Optimal.Moderate.RestrictedScore

/-!
# The positive array on a rectangle of ordered labels

The estimate allows either coordinate list to have a common support
restriction. With the identity embedding it applies to the entire array.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n h g : ℕ} {T G D : Type} [Fintype T] [DecidableEq T]
    [Fintype D] [DecidableEq D] [Fintype G] [Nonempty T] [Nonempty D]

def triple (t s : Fin n) (v : Wave n T G) : Wave n T G :=
  top t (middle t s (lastTest s v))

def rectangle (I J : Finset (Fin n)) (v : Wave n T G) : ℝ :=
  ∑ s ∈ J, ∑ t ∈ I, weight (triple t s v)

def subscore (I J : Finset (Fin n)) (F : Fin n → Fin n → Prop)
    [DecidableRel F] (v : Wave n T G) : ℝ :=
  ∑ s ∈ J, ∑ t ∈ I with F t s, weight (triple t s v)

omit [Nonempty T] in
theorem subscore_le (I J : Finset (Fin n)) (F : Fin n → Fin n → Prop)
    [DecidableRel F] (v : Wave n T G) :
    subscore I J F v ≤ rectangle I J v := by
  apply Finset.sum_le_sum
  intro s _
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => weight_nonneg _)

def yLoss (I : Finset (Fin n)) (h : ℕ) (v : Wave n T G) :=
  weight (v - row (ys I) h v)

theorem last_bound (J : Finset (Fin n)) (hg : 0 < g) (v : Wave n T G) :
    ∑ s ∈ J, weight (lastTest s v) ≤
      2 * ((((Fintype.card T : ℝ) + g) / Fintype.card T) * weight v + J.card * yLoss J g v) := by
  have hz (i : Fin J.card) : ys J i ≠ target := by simp [ys,half,target]
  have he : (site target).act ((1 : CMatrix T) * (1 : CMatrix T)ᴴ) v = v := by
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Block.act_one]
  rw [← sum_inside]
  refine le_trans ?_ (link_estimate (ys J) hz (iso_id _) hg v he)
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg weight (link_symm (hz i) v))

theorem rectangle_restricted {I J : Finset (Fin n)} (hd : Disjoint I J)
    (hh : 0 < h) (hg : 0 < g) {K : Matrix T D ℂ} (hk : Kᴴ * K = 1)
    (v : Wave n T G) (hv : supported K I v ∨ supported K J v) :
    rectangle I J v ≤
      4 * (((Fintype.card T : ℝ) * Fintype.card D + h) / (Fintype.card T : ℝ)^2) *
        ((((Fintype.card T : ℝ) + g) / Fintype.card T) * weight v + J.card * yLoss J g v)
        + 2 * J.card * I.card * xyLoss I h v := by
  let a := ((Fintype.card T : ℝ) * Fintype.card D + h) / (Fintype.card T : ℝ)^2
  have hb (s : Fin n) (hs : s ∈ J) : (∑ t ∈ I, weight (triple t s v)) ≤
      2 * (a * weight (lastTest s v) + I.card * xyLoss I h v) := by
    have he : s ∉ I := Finset.disjoint_left.mp hd.symm hs
    have hu : (∑ t ∈ I, weight (triple t s v)) ≤
        2 * (a * weight (lastTest s v) + I.card * xyLoss I h (lastTest s v)) := by
      rcases hv with hi|hj
      · exact upper_pair_bound he hh hk _ (support_last hi s)
      · exact lower_pair_bound he hh hk _ (support_last hj s s hs)
    exact hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (xyLoss_last he h v) (by positivity)))
      (by positivity))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (last_bound J hg v)
    (show 0 ≤ a by unfold a; positivity)) le_rfl) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold a
  exact le_of_eq (by ring)

theorem rectangle_bound {I J : Finset (Fin n)} (hd : Disjoint I J)
    (hh : 0 < h) (hg : 0 < g) (v : Wave n T G) :
    rectangle I J v ≤
      4 * (((Fintype.card T : ℝ)^2 + h) / (Fintype.card T : ℝ)^2) *
        ((((Fintype.card T : ℝ) + g) / Fintype.card T) * weight v + J.card * yLoss J g v)
        + 2 * J.card * I.card * xyLoss I h v := by
  have he : supported (1 : CMatrix T) I v := by
    intro t _
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Block.act_one]
  simpa only [pow_two] using rectangle_restricted hd hh hg (iso_id T) v (Or.inl he)

end QuantumSwitch.Accuracy.Optimal.Moderate
