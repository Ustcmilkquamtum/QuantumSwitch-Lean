import Accuracy.Optimal.Moderate.Assembled

/-!
# Combining the branchwise three-projector scores

The common support may vary between histories. Only its rank enters
the estimate. The two row tails are charged before any rectangular
subselection.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n k h g : ℕ} [NeZero k] {G : Type} [Fintype G] {a : ℝ}

def scoreCost (k n g : ℕ) (a w y z : ℝ) :=
  4 * a * ((((k : ℝ) + g) / k) * w + n * y) + 2 * n * n * z

omit [NeZero k] in
theorem scoreCost_mono {w y z w' y' z' : ℝ} (ha : 0 ≤ a)
    (hw : w ≤ w') (hy : y ≤ y') (hz : z ≤ z') :
    scoreCost k n g a w y z ≤ scoreCost k n g a w' y' z' := by
  unfold scoreCost
  gcongr

omit [NeZero k] in
theorem scoreCost_sum {R : Type} [Fintype R] (w y z : R → ℝ) :
    (∑ i, scoreCost k n g a (w i) (y i) (z i)) =
      scoreCost k n g a (∑ i, w i) (∑ i, y i) (∑ i, z i) := by
  simp only [scoreCost,Finset.mul_sum,← Finset.sum_add_distrib]

def SupportedBlock (a : ℝ) (h : ℕ) (I J : Finset (Fin n)) (v : Wave n (Fin k) G) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (K : Matrix (Fin k) D ℂ), Kᴴ * K = 1 ∧
    ((k : ℝ) * Fintype.card D + h) / (k : ℝ)^2 ≤ a ∧
    (supported K I v ∨ supported K J v)

omit [Fintype G] in
theorem supported_full (h : ℕ) (I J : Finset (Fin n)) (v : Wave n (Fin k) G) :
    SupportedBlock (((k : ℝ)^2 + h) / (k : ℝ)^2) h I J v := by
  refine ⟨Fin k,inferInstance,inferInstance,inferInstance,1,iso_id _,?_,.inl ?_⟩
  · simp [pow_two]
  · intro t _
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Block.act_one]

theorem supported_cost {I J : Finset (Fin n)} (hd : Disjoint I J) (hh : 0 < h) (hg : 0 < g)
    {v : Wave n (Fin k) G} (hv : SupportedBlock a h I J v) :
    rectangle I J v ≤ scoreCost k n g a (weight v) (yLoss J g v) (xyLoss I h v) := by
  obtain ⟨D,hf,he,hn,K,hK,ha,hs⟩ := hv
  have he := rectangle_restricted hd hh hg hK v hs
  rw [Fintype.card_fin] at he
  refine he.trans ?_
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have hw := weight_nonneg v
  have hy : 0 ≤ yLoss J g v := weight_nonneg _
  have hz : 0 ≤ xyLoss I h v := weight_nonneg _
  have hi : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hj : J.card ≤ n := by simpa using Finset.card_le_univ J
  unfold scoreCost
  gcongr

namespace Ensemble

variable {M : Machine k n} {C : Protocol k n} (E : Ensemble M C)

def score (I J : E.Index → Finset (Fin n)) (v : State C) :=
  ∑ i, rectangle (I i) (J i) (E.assembled i v)

variable [DecidableEq (Space C (Private k) (Fin k))]

theorem score_bound (I J : E.Index → Finset (Fin n))
    (hd : ∀ i, Disjoint (I i) (J i))
    (hi : ∀ i, I i ⊆ E.eligible 0 i) (hj : ∀ i, J i ⊆ E.eligible 1 i)
    (hh : 0 < h) (hg : 0 < g) (ha : 0 ≤ a) (v : State C)
    (hs : ∀ i, SupportedBlock a h (I i) (J i) (E.assembled i v)) :
    E.score I J v ≤ scoreCost k n g a (E.total v)
      (E.moment 1 (some false) (g+1) v) (E.moment 0 (some true) (h+1) v) := by
  unfold score
  refine (Finset.sum_le_sum fun i _ => supported_cost (hd i) hh hg (hs i)).trans ?_
  rw [scoreCost_sum,assembled_total]
  exact scoreCost_mono ha le_rfl (E.assembled_y 1 J hj g v) (E.assembled_xy 0 I hi h v)

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
