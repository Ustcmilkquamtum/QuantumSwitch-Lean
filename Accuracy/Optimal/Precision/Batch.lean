import Accuracy.Optimal.Precision.Interior
import Accuracy.Optimal.Precision.Endpoint

/-!
# The active A slices before applying the visible frame

The simultaneous row of all k slices is a partial coordinate extraction
followed by the rotated private columns and the Bell normalization.
Its mixed Gram matrix uses the true metric with both endpoint indices.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

set_option synthInstance.maxSize 512

def pick (K : ℕ) (c : Bit) : Matrix (Tag K × Pair k) (Fin k × Code k K) ℂ :=
  Matrix.of fun p j =>
    if (p.2.2,p.1,(1 : Bit),c,p.2.1) = j then 1 else 0

theorem pick_apply (K : ℕ) (c : Bit) (v : Fin k × Code k K → ℂ)
    (a : Tag K) (p : Pair k) :
    (pick K c *ᵥ v) (a,p) = v (p.2,a,1,c,p.1) := by
  simp [Matrix.mulVec,dotProduct,pick,ite_mul]

theorem pick_iso (k K : ℕ) (c : Bit) :
    pick (k := k) K c * (pick (k := k) K c)ᴴ = 1 := by
  ext ⟨a,x,i⟩ ⟨b,y,j⟩
  rw [Matrix.mul_apply]
  simp only [pick,Matrix.of_apply,ite_mul,one_mul,zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  grind

theorem pick_bound (k K : ℕ) (c : Bit) : Bound 1 (pick (k := k) K c) := by
  have hi : ((pick (k := k) K c)ᴴ)ᴴ * (pick (k := k) K c)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose,pick_iso]
  simpa using (iso_bound hi).adjoint (by norm_num)

/-- The first index in both rows and columns is a conserved visible tag. -/
def lane (G : Geometry k) (O : Angles k K) (c : Bit) :
    Matrix (Tag K × Raw k) (Tag K × Pair k) ℂ :=
  Matrix.of fun u p => if u.1 = p.1 then
    left (rotated G (O (angle p.1 c)) c p.2) u.2 else 0

theorem lane_pair (G : Geometry k) (O : Angles k K) (c d : Bit) (a b : Tag K)
    (p q : Pair k) :
    ((lane G O c)ᴴ * lane G O d) (a,p) (b,q) =
      if b = a then overlap (rotated G (O (angle a c)) c p)
        (rotated G (O (angle b d)) d q) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : b = a
  · subst b
    simp only [lane, Matrix.conjTranspose_apply, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact left_pair _ _
  · simp [lane, mul_ite, Finset.sum_ite_irrel, h]

theorem lane_iso (G : Geometry k) (O : Angles k K) (c : Bit) :
    (lane G O c)ᴴ * lane G O c = 1 := by
  ext ⟨a,p⟩ ⟨b,q⟩
  rw [lane_pair]
  by_cases h : b = a
  · subst b
    simp [rotated_same,Matrix.one_apply]
  · simp [h,Ne.symm h]

theorem lane_mixed (G : Geometry k) (O : Angles k K) (v : Tag K × Pair k → ℂ)
    (a : Tag K) (p : Pair k) :
    (((lane G O 0)ᴴ * lane G O 1) *ᵥ v) (a,p) =
      (linkMetric G O a *ᵥ fun q => v (a,q)) p := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [lane_pair,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,angle_zero,angle_one,rotated_cross]
  rfl

theorem link_bound {G : Geometry k} (O : Angles k K) {z : ℝ}
    (hz : Bound (z^2) (metric G)) (a : Tag K) : Bound (z^2) (linkMetric G O a) := by
  have hu := iso_bound (Matrix.mem_unitaryGroup_iff'.mp (O a.1).property)
  have hv := (iso_bound (Matrix.mem_unitaryGroup_iff'.mp (O a.2).property)).adjoint (by simp)
  simpa [linkMetric] using hv.comp (hz.comp hu (by simp)) (by positivity)

theorem lane_cross_bound {G : Geometry k} (O : Angles k K) {z : ℝ}
    (hz : Bound (z^2) (metric G)) : Bound (z^2) ((lane G O 0)ᴴ * lane G O 1) := by
  intro v
  rw [weight_prod,weight_prod v, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [lane_mixed]
  exact link_bound O hz a _

def batch (G : Geometry k) (O : Angles k K) (c : Bit) :
    Matrix (Tag K × Raw k) (Fin k × Code k K) ℂ :=
  bell k • (lane G O c * pick K c)

theorem batch_fresh (G : Geometry k) (O : Angles k K) (c : Bit) :
    Bound (1 / k) (batch G O c) := by
  simpa only [batch, bell_norm_sq, one_mul, mul_one,one_div] using
    ((pick_bound k K c).comp (iso_bound (lane_iso G O c)) (by simp)).scalar (bell k)

theorem batch_mixed {G : Geometry k} (O : Angles k K) {z : ℝ}
    (hz : Bound (z^2) (metric G)) : Bound ((z/k)^2) ((batch G O 0)ᴴ * batch G O 1) := by
  have hm := (pick_bound k K 1).comp (lane_cross_bound O hz) (sq_nonneg _)
  have hn := hm.comp ((pick_bound k K 0).adjoint (by simp)) (by simp)
  rw [batch,batch, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, show star (bell k) = bell k from conj_bell _,bell_sq,
    Matrix.mul_assoc (pick K 0)ᴴ,← Matrix.mul_assoc (lane G O 0)ᴴ]
  simpa [div_eq_mul_inv, mul_pow, mul_comm (z^2)] using hn.scalar ((k : ℂ)⁻¹)

theorem batch_entry (G : Geometry k) (O : Angles k K) (a : Tag K) (c : Bit)
    (i : Fin k) (e : Raw k) (x : Code k K) :
    batch G O c (a,e) (i,x) = coreA G O 1 e (a,0,c,i) x := by
  rcases x with ⟨b,r,d,j⟩
  rw [batch,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  have hr : r = 0 ∨ r = 1 := (show ∀ b : Bit, b = 0 ∨ b = 1 from by decide) r
  rcases hr with rfl|rfl
  · simp [pick, coreA_0,axis,embed]
  · rw [coreA_1]
    by_cases ha : a = b <;> by_cases hc : c = d <;>
      simp [pick,lane,axis,embed,column, Matrix.one_apply,Fintype.sum_prod_type,
        mul_ite,ite_mul,ite_and,ha,hc]

end QuantumSwitch.Accuracy.Optimal.Precision
