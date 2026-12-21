import Accuracy.Optimal.Moderate.MarkNorm

/-! # An arbitrary operator on the two external indices -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

def socketWrite (x : Site n → Fin k) (q : Pair k) := update (update x ref q.1) target q.2

theorem socketWrite_stained (x : Site n → Fin k) (q : Pair k) (c : Pattern n) :
    stained c (socketWrite x q) = stained c x := by
  funext t
  simp [stained,socketWrite,ref,target,stored,half]

theorem cloud_spread (c : Pattern n) (M : CMatrix (Pair k)) (v : Dense k n G)
    (x : Site n → Fin k) (g : G) :
    cloud c (spread M v) (x,g) =
      ∑ q, M (x ref,x target) q * cloud c v (socketWrite x q,g) := by
  rw [cloud_apply]
  change panel _ (spread M v) _ = _
  rw [panel_spread,Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cloud_apply,socketWrite_stained]
  simp [socketWrite,panel,ref,target]

theorem y_spread (I : Finset (Fin n)) (h : ℕ) (c : Pattern n)
    (M : CMatrix (Pair k)) (v : Dense k n G) (x : Site n → Fin k) (g : G) :
    row (ys I) h (cloud c (spread M v)) (x,g) =
      ∑ q, M (x ref,x target) q * row (ys I) h (cloud c v) (socketWrite x q,g) := by
  have hr (i) : ys I i ≠ ref := by simp [ys,half,ref]
  have ht (i) : ys I i ≠ target := by simp [ys,half,target]
  have hh (q : Pair k) : socketWrite x q ∘ ys I = x ∘ ys I := by
    rw [socketWrite,update_restrict _ ht,update_restrict _ hr]
  have he (q : Pair k) (y : Words I.card (Fin k)) :
      overwrite (ys I) (socketWrite x q) y = socketWrite (overwrite (ys I) x y) q := by
    rw [socketWrite,socketWrite,overwrite_update _ ht,overwrite_update _ hr]
  simp only [row,Block.act_apply,ports,cloud_spread,hh,he,overwrite_out _ hr,overwrite_out _ ht,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Stable.spread (hv : Stable a r v) (M : CMatrix (Pair k)) :
    Stable a r (Moderate.spread M v) := by
  intro c i
  funext ⟨x,g⟩
  rw [y_spread,cloud_spread,hv c i]

def stripPanel (v : Dense k n G) (z : Words n (Ink k) × G) : Pair k → ℂ :=
  fun i => v (i,z)

theorem stripPanel_spread (M : CMatrix (Pair k)) (v : Dense k n G) (z : Words n (Ink k) × G) :
    stripPanel (spread M v) z = M *ᵥ stripPanel v z := by
  funext i
  change panel i (spread M v) z = _
  rw [panel_spread,Finset.sum_apply]
  rfl

theorem stripPanel_weight [Fintype G] (v : Dense k n G) :
    weight v = ∑ z, weight (stripPanel v z) := by
  rw [weight,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem stripPanel_overlap [Fintype G] (u v : Dense k n G) :
    overlap u v = ∑ z, overlap (stripPanel u z) (stripPanel v z) := by
  rw [overlap,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem spread_adjoint [Fintype G] (M : CMatrix (Pair k)) (u v : Dense k n G) :
    overlap u (spread M v) = overlap (spread Mᴴ u) v := by
  rw [stripPanel_overlap,stripPanel_overlap]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [stripPanel_spread,stripPanel_spread,adjoint_pair]

theorem spread_bound [Fintype G] {M : CMatrix (Pair k)} {z : ℝ} (h : Bound z M)
    (v : Dense k n G) : weight (spread M v) ≤ z * weight v := by
  rw [stripPanel_weight,stripPanel_weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [stripPanel_spread]
  exact h _

theorem window_bound (U : Pair k → ℂ) : Bound ((weight U)^2) (window U) := by
  intro v
  let u : Pair k → ℂ := fun i => conj (U i)
  have he : window U *ᵥ v = overlap u v • u := by
    funext i
    simp [Matrix.mulVec,dotProduct,window,overlap,u,Finset.sum_mul,mul_right_comm]
  have hw : weight u = weight U := by simp [u,weight]
  rw [he,weight_scale,hw]
  have hc := overlap_sq u v
  rw [hw] at hc
  exact (mul_le_mul_of_nonneg_right hc (weight_nonneg _)).trans_eq (by ring)


end QuantumSwitch.Accuracy.Optimal.Moderate
