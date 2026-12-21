import Accuracy.Optimal.Moderate.PrivateFilter

/-! # Completeness on a private record with arbitrary circuit state -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {T X Y : Register} {n : ℕ} {E R : Type}
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    {C : Comb T X Y n} {s : Fin n}

omit [DecidableEq E] in
theorem record_mul (s : Fin n) (M N : CMatrix E) (v : Space C E R → ℂ) :
    recordOp C R s M (recordOp C R s N v) = recordOp C R s (M*N) v := by
  funext ⟨r,h,z⟩
  simp only [recordOp_apply,Matrix.mul_apply,update_self,update_idem,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

omit [DecidableEq E] in
theorem record_sum {A : Type} [Fintype A] (s : Fin n) (M : A → CMatrix E)
    (v : Space C E R → ℂ) :
    recordOp C R s (∑ i, M i) v = ∑ i, recordOp C R s (M i) v := by
  funext ⟨r,h,z⟩
  simp only [recordOp_apply,Matrix.sum_apply,Finset.sum_mul,Finset.sum_apply]
  rw [Finset.sum_comm]

theorem record_one (s : Fin n) (v : Space C E R → ℂ) :
    recordOp C R s (1 : CMatrix E) v = v := by
  funext ⟨r,h,z⟩
  simp [recordOp_apply,Matrix.one_apply,ite_mul]

theorem record_complete {A : Type} [Fintype A] (s : Fin n) (M : A → CMatrix E)
    (hM : ∑ i, (M i)ᴴ * M i = 1) (u v : Space C E R → ℂ) :
    ∑ i, overlap (recordOp C R s (M i) u) (recordOp C R s (M i) v) = overlap u v := by
  have h := congrArg (fun N => overlap u (recordOp C R s N v)) hM
  rw [record_sum,overlap_sum_right,record_one] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [← record_mul,recordOp_adjoint s (M i)ᴴ,Matrix.conjTranspose_conjTranspose]

variable {k : ℕ} [NeZero k]

def vacate (M : Matrix (Pair k) (Private k) ℂ) (x : Pair k) : CMatrix (Private k) :=
  Matrix.of fun i j => if i = vacuum k then M x j else 0

theorem vacate_complete (M : Matrix (Pair k) (Private k) ℂ) :
    ∑ x, (vacate M x)ᴴ * vacate M x = Mᴴ * M := by
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (vacuum k) (Finset.mem_univ _)]
  · simp [vacate]
  · intro e _ he
    simp [vacate,he]

theorem vacate_weight (D : Geometry k) (s : Fin n) (u : Space C (Private k) R → ℂ) :
    ∑ f, ∑ x, weight (recordOp C R s (vacate (filterBranch D f) x) u) = weight u := by
  let M : Flag × Pair k → CMatrix (Private k) := fun p => vacate (filterBranch D p.1) p.2
  have he : ∑ i, (M i)ᴴ * M i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [M,vacate_complete,filter_branch_complete]
  have h := record_complete s M he u u
  rw [Fintype.sum_prod_type] at h
  apply Complex.ofReal_injective
  simpa only [M,overlap_self,Complex.ofReal_sum] using h


end QuantumSwitch.Accuracy.Optimal.Moderate
