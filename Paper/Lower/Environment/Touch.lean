import Paper.Lower.Environment.Embedding
import Accuracy.Lower.Frame.Readout

/-!
# Single-step contractions on a fresh Kraus record with ancillary memory
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open scoped Kronecker

variable {n : ℕ} {T X Y : Register} {R E Z W : Type}
  [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  [Fintype R]

theorem touch_identity (c : Comb T X Y n) (p : Fin n) (v : Space c E Z → ℂ) :
    touch c p 1 v = v := by
  funext ⟨z,h,y⟩
  simp [touch_apply, Matrix.one_apply]

omit [Fintype Z] in
theorem seen_identity (A : E → CMatrix T) (z w : Z) (e : E) (x y : T) :
    seen A (1 : CMatrix (Z × E)) ((z,e),x) (w,y) =
      if z = w then A e x y else 0 := by
  by_cases h : z = w <;> simp [seen, Matrix.one_apply, h]

theorem seen_iso {A : E → CMatrix T} (ha : innerStep A A = 1) (v : Z × T → ℂ) :
    weight (seen A (1 : CMatrix (Z × E)) *ᵥ v) = weight v := by
  let M := seen A (1 : CMatrix (Z × E))
  have he : Mᴴ * M = 1 := by
    ext ⟨z,x⟩ ⟨w,y⟩
    have hh := congrFun (congrFun ha x) y
    simp only [innerStep, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply] at hh
    by_cases h : z = w <;>
      simp [M, Matrix.mul_apply, Fintype.sum_prod_type, seen_identity, h, Matrix.one_apply,
        mul_ite, hh, eq_comm (a := w)]
  apply Complex.ofReal_injective
  change (weight (M *ᵥ v) : ℂ) = _
  rw [← overlap_self, ← overlap_self, adjoint_pair, Matrix.mulVec_mulVec, he, one_mulVec]

variable (ι : R ↪ E) (d : E) (D : R → CMatrix W)

/-- After reading a chosen environment, put a fixed basis state d into its record. -/
def readStep : CMatrix ((Z × W) × E) :=
  of fun x y => if x.1.1 = y.1.1 ∧ x.2 = d then embed ι D y.2 x.1.2 y.1.2 else 0

omit [Fintype Z] [Fintype W] [DecidableEq W] in
theorem read_seen (A : R → CMatrix T) (z u : Z) (w v : W) (e : E) (x y : T) :
    seen (embed ι A) (readStep ι d D) (((z,w),e),x) ((u,v),y) =
      if z = u ∧ e = d then (∑ i, D i ⊗ₖ A i) (w,x) (v,y) else 0 := by
  rw [seen, Matrix.of_apply]
  split
  · rename_i h
    simp only [readStep, Matrix.of_apply, h, true_and, ite_true, Matrix.sum_apply,
      Matrix.kroneckerMap_apply]
    rw [embed_sum ι A (fun e M => embed ι D e w v * M x y) (by simp)]
    simp
  · rename_i h
    simp [readStep,h]

omit [DecidableEq W] in
theorem read_seen_action (A : R → CMatrix T) (u : (Z × W) × T → ℂ) (z : Z)
    (w : W) (e : E) (x : T) :
    (seen (embed ι A) (readStep ι d D) *ᵥ u) (((z,w),e),x) =
      if e = d then ((∑ i, D i ⊗ₖ A i) *ᵥ fun y : W × T => u ((z,y.1),y.2)) (w,x)
      else 0 := by
  by_cases h : e = d <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, read_seen,h]

omit [DecidableEq W] in
theorem read_seen_bound (A : R → CMatrix T)
    {a : ℝ} (h : Bound a (∑ i, D i ⊗ₖ A i)) (u : (Z × W) × T → ℂ) :
    weight (seen (embed ι A) (readStep ι d D) *ᵥ u) ≤ a * weight u := by
  simp only [weight, Fintype.sum_prod_type, read_seen_action]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hh := h (fun y : W × T => u ((z,y.1),y.2))
  simpa [weight, Fintype.sum_prod_type, apply_ite, ite_pow] using hh

theorem step_bound {c : Comb T X Y n} {p : Fin n} {b : Base T E n}
    {A : R → CMatrix T} (hp : b.family p = embed ι A)
    {v : Space c E (Z × W) → ℂ} (hv : v ∈ sector c (Z × W) (b.before p.val))
    {a : ℝ} (h : Bound a (∑ i, D i ⊗ₖ A i)) :
    weight (touch c p (readStep ι d D) v) ≤ a * weight v := by
  have : Nonempty E := ⟨d⟩
  have he := fresh_le (readStep ι d D) (1 : CMatrix ((Z × W) × E)) hv (a := a)
    (fun u => by
      rw [seen_iso (b.iso p), hp]
      exact read_seen_bound ι d D A h u)
  rwa [touch_identity] at he

end

end QuantumSwitch.Paper.Lower.Environment
