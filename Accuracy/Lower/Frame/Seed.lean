import Accuracy.Lower.Frame.RecordOp

/-!
# Separating the outgoing X label from an earlier mark

A single combined replacement at s stores x entirely in its private
output. This factorization is preserved when the circuit continues.
The remaining vector carries the incoming index y and has bounded
weight even when all the differentiated directions are included.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped Kronecker

variable {k n : ℕ} {T X Y : Register} {C : Comb T X Y n}
  {R E U : Type} [Fintype R] [DecidableEq R] [Fintype E] [Fintype U]

def grab (C : Comb T X Y n) (E R : Type) (y : Fin k) :
    (Space C E (Fin k × R) → ℂ) →ₗ[ℂ] (Space C E R → ℂ) where
  toFun v z := v ((y,z.1),z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq R] in
theorem weight_grab (v : Space C E (Fin k × R) → ℂ) :
    (∑ y, weight (grab C E R y v)) = weight v := by
  exact (gather_weight (fun y => grab C E R y v)).symm

omit [Fintype R] [Fintype E] in
theorem grab_mem {p : Family T E n → Prop} {v : Space C E (Fin k × R) → ℂ}
    (y : Fin k) (hv : v ∈ sector C (Fin k × R) p) :
    grab C E R y v ∈ sector C R p := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨A,hA,⟨a,r⟩,x,rfl⟩
    by_cases h : a = y
    · subst a
      have he : grab C E R y (atom C A (y,r) x) = atom C A r x := by
        funext z
        simp [atom, grab]
      rw [he]
      exact atom_mem hA _ _
    · have he : grab C E R y (atom C A (a,r) x) = 0 := by
        funext z
        simp [atom, grab, h]
      rw [he]
      exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

omit [Fintype U] in
theorem tensor_vector (M : Matrix U E ℂ) (v : R × E → ℂ) (r : R) (i : U) :
    (((1 : CMatrix R) ⊗ₖ M) *ᵥ v) (r,i) = (M *ᵥ fun j => v (r,j)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

def plug (x : Fin k) : Matrix (Pair k) (Fin k) ℂ :=
  Matrix.of fun p i => if p = (x,i) then 1 else 0

theorem plug_apply (x : Fin k) (v : Fin k → ℂ) (p : Pair k) :
    (plug x *ᵥ v) p = if x = p.1 then v p.2 else 0 := by
  simp [plug, Matrix.mulVec, dotProduct, Prod.ext_iff, ite_and, ite_mul, eq_comm]

theorem unplug (x : Fin k) (v : Pair k → ℂ) (i : Fin k) :
    ((plug x)ᴴ *ᵥ v) i = v (x,i) := by
  simp [plug, Matrix.mulVec, dotProduct, ite_mul]

def seedRaw (k : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Matrix ((Fin k × R) × Private k) (Block k R × Pair k) ℂ :=
  ((1 : CMatrix (Fin k × R)) ⊗ₖ store k) *
    Matrix.of (fun (p : (Fin k × R) × Fin k) (q : Block k R × Pair k) => if p.1.1 = q.2.1 then
      collect k R (p.1.2,p.2) (q.1,q.2.2) else 0)

theorem seed_raw_apply (v : Block k R × Pair k → ℂ) (y : Fin k) (r : R) (e : Private k) :
    (seedRaw k R *ᵥ v) ((y,r),e) =
      (store k *ᵥ fun i => (collect k R *ᵥ fixedX v y) (r,i)) e := by
  rw [seedRaw, ← Matrix.mulVec_mulVec, tensor_vector]
  congr 2
  funext i
  simp [Matrix.mulVec, dotProduct, fixedX, Fintype.sum_prod_type, ite_mul]

theorem seed_raw_bound (k : ℕ) [NeZero k] (R : Type) [Fintype R] [DecidableEq R] :
    Bound (k : ℝ)⁻¹ (seedRaw k R) := by
  intro v
  rw [← fixedX_weight v, Finset.mul_sum]
  have he : weight (seedRaw k R *ᵥ v) =
      ∑ y, ∑ r, weight (fun e => (seedRaw k R *ᵥ v) ((y,r),e)) := by
    simp only [weight, Fintype.sum_prod_type]
  rw [he]
  apply Finset.sum_le_sum
  intro y _
  simp_rw [seed_raw_apply, iso_weight (store_iso k)]
  exact (by rw [← weight_prod (collect k R *ᵥ fixedX v y)]; exact collect_bound k R _)

namespace Geometry

def seedMap (G : Geometry k) (d : Bit) (R : Type) [Fintype R] [DecidableEq R] :
    Matrix ((Fin k × R) × Private k) (Block k R × Private k) ℂ :=
  seedRaw k R * ((1 : CMatrix (Block k R)) ⊗ₖ G.decode d)

theorem seed_bound [NeZero k] (G : Geometry k) (d : Bit) (R : Type)
    [Fintype R] [DecidableEq R] :
    Bound ((k : ℝ)⁻¹ * 4) (G.seedMap d R) :=
  (G.decode_bound d).tensor_left.comp (seed_raw_bound k R) (by positivity)

/-- Reinsert x on the outgoing private leg, restoring the inverse metric. -/
def writeX (G : Geometry k) (c : Bit) (x : Fin k) : CMatrix (Private k) :=
  (G.decode c)ᴴ * (plug x * (store k)ᴴ)

theorem writeX_adjoint (G : Geometry k) (c : Bit) (v : Private k → ℂ) :
    ∑ x, weight ((G.writeX c x)ᴴ *ᵥ v) ≤ 4 * weight v := by
  simp only [writeX, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mulVec_mulVec, iso_weight (store_iso k)]
  refine le_trans (le_of_eq ?_) (G.decode_bound c v)
  rw [weight_prod (G.decode c *ᵥ v)]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg weight (funext (unplug x _))

theorem writeX_sum (G : Geometry k) (c : Bit) (s : Fin n) (v : Space C (Private k) R → ℂ) :
    ∑ x, weight (recordOp C R s (G.writeX c x)ᴴ v) ≤ 4 * weight v := by
  simp only [recordOp, split_weight s, touch_record]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  simp only [weight_prod (X := R) (Y := Private k), tensor_vector]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => G.writeX_adjoint c _

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
