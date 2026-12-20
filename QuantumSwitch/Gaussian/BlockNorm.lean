import QuantumSwitch.Gaussian.BlockWords

/-! # Uniform trace bounds for words of contractions -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L R : Type} [Fintype L] [DecidableEq L]

theorem entry_control (A : Matrix L L ℂ) (i j : L) : ‖A i j‖ ≤ ‖A‖ := by
  have h := lengthSq_mv A (Pi.single j 1)
  have hu : lengthSq (Pi.single j (1:ℂ)) = 1 := by
    simp [lengthSq,Pi.single_apply,apply_ite norm,ite_pow]
  simp only [hu,mul_one,Matrix.mulVec_single,MulOpposite.op_one,one_smul] at h
  have he : ‖A i j‖^2 ≤ lengthSq (A.col j) :=
    single_le_sum (f := fun k => ‖A k j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact le_of_sq_le_sq (he.trans h) (norm_nonneg _)

theorem trace_control (A : Matrix L L ℂ) (ha : ‖A‖ ≤ 1) : ‖A.trace‖ ≤ Fintype.card L := by
  unfold trace
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => (entry_control A i i).trans ha)).trans_eq
    (by simp))

theorem word_control [Nonempty L] {p : ℕ} (A : Fin p → Matrix L L ℂ) (ha : ∀ i, ‖A i‖ ≤ 1) :
    ‖(List.ofFn A).prod‖ ≤ 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_mul (ha _)
      (ih (fun i => A i.succ) (fun _ => ha _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem pair_control [Nonempty L] {p : ℕ} (A : R → Matrix L L ℂ) (ha : ∀ i, ‖A i‖ ≤ 1)
    (i j : Fin p → R) : ‖pairWord A i j‖ ≤ Fintype.card L := by
  refine trace_control _ (word_control _ fun t => (norm_mul_le _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end QuantumSwitch.Gaussian
