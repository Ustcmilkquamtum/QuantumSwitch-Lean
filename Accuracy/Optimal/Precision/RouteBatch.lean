import Accuracy.Optimal.Precision.Route

/-!
# Transporting the active Gram bounds to a whole protocol step

The same apparatus acts on every column of the k-slice batch. Exposing
it as a single isometry ensures the mixed Gram matrix keeps the metric
factor z, even after including all helper branches.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker
open Moments
set_option synthInstance.maxSize 512

namespace Route

variable {X Y M N : Register} (W : Route k K X Y M N)

def batchIn : Matrix ((Fin k × Code k K) × M) (Fin k × X) ℂ :=
  Iso.perm ((1 : CMatrix (Fin k)) ⊗ₖ W.start) (Equiv.prodAssoc _ _ _) (Equiv.refl _)

theorem batchIn_iso (h : W.Ready) : W.batchInᴴ * W.batchIn = 1 :=
  Iso.perm_iso (Iso.left _ h.start) _ _

def batchOut : Matrix (Release k × Hide K N) ((Tag K × Raw k) × M) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.1.1 ∧ p.2.2.1 = 0 then
      W.collect (p.1,p.2.2.2) (q.1.2,q.2) else 0

theorem sum_hide (f : Release k × Hide K N → ℂ) :
    (∑ p, f p) =
      ∑ r, ∑ a : Tag K, ∑ s : Fin 4, ∑ n : N, f (r,a,s,n) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]

theorem batchOut_iso (h : W.Ready) : W.batchOutᴴ * W.batchOut = 1 := by
  ext ⟨⟨a,e⟩,m⟩ ⟨⟨b,f⟩,p⟩
  rw [Matrix.mul_apply, sum_hide, Matrix.one_apply]
  by_cases hab : b = a
  · subst b
    have he := congrArg (fun T => T (e,m) (f,p)) h.collect
    rw [Matrix.mul_apply,Fintype.sum_prod_type, Matrix.one_apply] at he
    simpa [batchOut, mul_ite,ite_and, Finset.sum_ite_irrel] using he
  · simp [batchOut, mul_ite,ite_and, Finset.sum_ite_irrel,hab,Ne.symm hab]

theorem batchOut_apply (G : Geometry k) (O : Angles k K) (c : Bit)
    (r : Release k) (a : Tag K) (s : Fin 4) (n : N)
    (i : Fin k) (u : Code k K) (m : M) :
    (W.batchOut * (batch G O c ⊗ₖ (1 : CMatrix M))) (r,a,s,n) ((i,u),m) =
      if s = 0 then
        ∑ e, W.collect (r,n) (e,m) * coreA G O 1 e (a,0,c,i) u
      else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  by_cases hs : s = 0 <;>
    simp [batchOut,Matrix.one_apply,ite_mul,mul_ite,hs,Finset.sum_ite_irrel,batch_entry]

theorem batch_factor (G : Geometry k) (O : Angles k K) (c : Bit) :
    (W.slot G O).batch c =
      W.batchOut * ((batch G O c ⊗ₖ (1 : CMatrix M)) * W.batchIn) := by
  classical
  ext ⟨r,a,s,n⟩ ⟨i,x⟩
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases hs : s = 0
    · subst s
      simp only [batchOut_apply,ite_true, batchIn, Iso.perm, Matrix.of_apply,
        Equiv.prodAssoc_apply, Equiv.refl_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, one_mul]
      simp [Slot.batch, Slot.slice, slot,openA_entry]
    · simp [Slot.batch, Slot.slice, slot,hs,batchOut_apply]
  · intro j _ hj
    simp [batchIn, Iso.perm, Matrix.one_apply, hj]
  · simp

theorem batch_fresh (h : W.Ready) (G : Geometry k) (O : Angles k K) (c : Bit) :
    Bound (1 / k) ((W.slot G O).batch c) := by
  rw [W.batch_factor]
  have hm := (iso_bound (W.batchIn_iso h)).comp
    (Precision.batch_fresh G O c).tensor_right (by positivity)
  simpa only [one_mul,mul_one] using hm.comp (iso_bound (W.batchOut_iso h)) (by simp)

theorem batch_cross (h : W.Ready) {G : Geometry k} (O : Angles k K) {z : ℝ}
    (hz : Bound (z^2) (metric G)) :
    Bound ((z/k)^2) (((W.slot G O).batch 0)ᴴ * (W.slot G O).batch 1) := by
  rw [W.batch_factor,W.batch_factor,Iso.pull_chain (W.batchOut_iso h),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc ((batch G O 0)ᴴ ⊗ₖ (1 : CMatrix M)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hu := iso_bound (W.batchIn_iso h)
  have hm := hu.comp (batch_mixed O hz).tensor_right (sq_nonneg _)
  simpa only [one_mul,mul_one] using hm.comp (hu.adjoint (by simp)) (by simp)

end Route

end QuantumSwitch.Accuracy.Optimal.Precision
