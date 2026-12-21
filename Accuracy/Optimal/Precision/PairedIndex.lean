import Accuracy.Optimal.Precision.SingleProbe

/-!
# Reindexing a single marked product between the physical and paired orders
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {q : ℕ}

def weave (q : ℕ) : Fin q ⊕ Fin q ≃ Fin (2*q) where
  toFun := Sum.elim timeA timeB
  invFun i := if i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
    else .inr ⟨i.val / 2, by omega⟩
  left_inv i := by
    rcases i with i|i
    · simp [timeA]
    · simp [timeB]; apply Fin.ext; dsimp; omega
  right_inv i := by
    dsimp only
    split <;> apply Fin.ext <;> simp only [Sum.elim_inl,Sum.elim_inr,timeA,timeB] <;> omega

theorem even_reindex {X : Type} [AddCommMonoid X] (f : Fin (2*q) → X) :
    (∑ s ∈ Prior.even (2*q), f s) = ∑ t : Fin q, f (timeA t) := by
  symm
  refine Finset.sum_bij (fun i _ => timeA i) (fun i _ => ?_) ?_ ?_ (fun _ _ => rfl)
  · simp [Prior.even,timeA]
  · intro i _ j _ h
    simp [timeA] at h
    exact Fin.ext h
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val / 2,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
    simp only [timeA]
    omega

theorem kernel_pairs {D : Type} (M : Fin (2*q) → CMatrix D)
    (h g : Fin (2*q) → D) :
    kernel M h g = kernel (fun s : Fin q => M (timeA s) ⊗ₖ M (timeB s))
      (pairs _ q h) (pairs _ q g) := by
  rw [kernel,Matrix.of_apply,← (weave q).prod_comp,Fintype.prod_sum_type]
  simp only [weave,Sum.elim_inl,Sum.elim_inr,Equiv.coe_fn_mk,kernel,Matrix.of_apply,
    Matrix.kroneckerMap_apply,pairs,Finset.prod_mul_distrib]

theorem kernel_pair_lone {D : Type} [DecidableEq D] (s : Fin q) (M : CMatrix D)
    (h g : Fin (2*q) → D) :
    kernel (lone (timeA s) M) h g =
      kernel (lone s (M ⊗ₖ (1 : CMatrix D))) (pairs _ q h) (pairs _ q g) := by
  rw [kernel_pairs]
  apply congrArg (fun N => kernel N (pairs D q h) (pairs D q g))
  funext t
  have hn : timeB t ≠ timeA s := by simp only [timeA,timeB,ne_eq,Fin.mk.injEq]; omega
  by_cases ht : t = s
  · subst t; simp [lone,hn]
  · have hm : timeA t ≠ timeA s := by simpa [timeA] using (show t.val ≠ s.val from fun he => ht (Fin.ext he))
    simp [lone,hn,hm,ht]

end QuantumSwitch.Accuracy.Optimal.Precision
