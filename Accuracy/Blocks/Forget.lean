import Accuracy.Cut.Dimension

/-!
# Reading the target while retaining a reference

The discarded control may be part of the environment of the pure
amplitude. For a basis-control input and an identity second channel,
the ideal reduced output is precisely the reference test of the first.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {T I X B : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]

def controlFirst (I T : Type) : (Fin 2 × (I × T)) ≃ (I × (Fin 2 × T)) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def forget (N : CMatrix (I × (Fin 2 × T))) : CMatrix (I × T) :=
  partialTraceA (N.submatrix (controlFirst I T) (controlFirst I T))

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem forget_sum [Fintype B] (N : B → CMatrix (I × (Fin 2 × T))) :
    forget (∑ b, N b) = ∑ b, forget (N b) := by
  ext
  simp only [forget,partialTraceA,Matrix.submatrix_apply,Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq T] [DecidableEq I] in
theorem forget_trace (N : CMatrix (I × (Fin 2 × T))) : (forget N).trace = N.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,forget,partialTraceA,
    Matrix.submatrix_apply,controlFirst,Equiv.coe_fn_mk,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem forget_pure (M : Matrix (Fin 2 × T) I ℂ) :
    forget (pure M) = ∑ b, pure (M.submatrix (fun t => (b,t)) id) := by
  ext
  simp [forget,partialTraceA,controlFirst,Cut.pure,Matrix.sum_apply]

omit [Fintype I] [DecidableEq I] in
theorem forget_inject (s : Fin 2) (M : Matrix T I ℂ) :
    forget (pure (inject T s * M)) = pure M := by
  ext ⟨i,t⟩ ⟨j,u⟩
  simp [forget,partialTraceA,controlFirst,Cut.pure,inject,Matrix.mul_apply,ite_mul,ite_and,
    apply_ite]

theorem forget_ideal (A : Channel T T) (s : Fin 2) (P : Matrix T I ℂ) :
    forget (reference (directed s A (Channel.idChannel T)).map (inject T s * P)) =
      reference A.map P := by
  obtain ⟨F,hf⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  have hi : (Channel.idChannel T).map =
      MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix T)) := rfl
  have he (B C : CMatrix T) : forget (pure (switchOp B C * (inject T s * P))) =
      pure (orderedOp B C s * P) := by
    rw [← Matrix.mul_assoc,switch_inject,Matrix.mul_assoc,forget_inject]
  rw [directed]
  split
  · rw [qSwitch_map_eq_ofKraus _ _ hf hi,hf,reference_kraus,reference_kraus,forget_sum]
    simp [he,Fintype.sum_prod_type,orderedOp]
  · rw [qSwitch_map_eq_ofKraus _ _ hi hf,hf,reference_kraus,reference_kraus,forget_sum]
    simp [he,Fintype.sum_prod_type,orderedOp]

theorem forget_test [Fintype X] [DecidableEq X]
    {A B : Channel X (Fin 2 × T)} {ε : ℝ} (h : CompleteBound A B ε)
    (P : Matrix X I ℂ) (hp : mass P = 1) {E : CMatrix (I × T)} (he : Good E) :
    (E * forget (reference A.map P)).trace.re ≤
      (E * forget (reference B.map P)).trace.re + ε := by
  have ht : (forget (reference A.map P)).trace = (forget (reference B.map P)).trace := by
    rw [forget_trace,forget_trace,reference_tp,reference_tp]
  have hd : traceNorm (forget (reference A.map P) - forget (reference B.map P)) ≤ 2*ε := by
    rw [forget,forget,← partialTraceA_sub]
    exact (traceNorm_partialTraceA_le_matrix _).trans (by
      change traceNorm ((reference A.map P - reference B.map P).submatrix
        (controlFirst I T) (controlFirst I T)) ≤ _
      rw [traceNorm_submatrix_equiv]; exact reference_close h P hp)
  linarith [(abs_le.mp (effect_error he ht hd)).2]

end QuantumSwitch.Accuracy.Blocks
