import Accuracy.Optimal.Shared.CollectiveFinite
import Accuracy.Optimal.Shared.ColumnJoin

/-! # Resolving each positive collective symbol into unit directions -/

open Matrix QIT
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Moments

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem normalize_ray [Nonempty T] (x : T → ℂ) :
    ∃ v : T → ℂ, weight v = 1 ∧ lengthSq x • ray v = ray x := by
  by_cases h : lengthSq x = 0
  · let i := Classical.arbitrary T
    refine ⟨direction i 1,direction_unit _ _,?_⟩
    rw [h,zero_smul,(lengthSq_eq_zero _).mp h]
    simp [ray]
  have hp := lt_of_le_of_ne (lengthSq_nonneg x) (Ne.symm h)
  let c := (Real.sqrt (lengthSq x))⁻¹
  refine ⟨c • x,?_,?_⟩
  · have he : c • x = (c:ℂ) • x := by ext; simp [Complex.real_smul]
    rw [he]
    change lengthSq ((c:ℂ) • x) = 1
    rw [lengthSq_smul,Complex.norm_real,Real.norm_of_nonneg (by unfold c; positivity)]
    rw [show c^2 = (lengthSq x)⁻¹ by unfold c; rw [inv_pow,Real.sq_sqrt hp.le],
      inv_mul_cancel₀ h]
  · rw [ray_scale,smul_smul,show c^2 = (lengthSq x)⁻¹ by unfold c; rw [inv_pow,
      Real.sq_sqrt hp.le],mul_inv_cancel₀ h,one_smul]

omit [DecidableEq T] in
theorem gram_row (x : T × T → ℂ) (i j : T) :
    ∑ b : T, ray (fun a => x (b,a)) i j = collectiveK x j i := by
  rw [collectiveK_entry]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem marked_symbol (F : RowRule (T × T) (n+1)) :
    ∑ r, (radialWeight (T × T) (n+1) * F.weight r) •
      ((collectiveK (F.sample r))ᵀ ⊗ₖ collectiveEffect n (F.sample r)) =
      (Fintype.card T : ℝ) • (1 : CMatrix (T × Words n T)) + aligned T n := by
  ext ⟨i,u⟩ ⟨j,v⟩
  have he := congrArg (fun M => M u v) (F.first_quadrature i j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.kroneckerMap_apply,transpose_apply,aligned,Matrix.of_apply]
  rw [he]
  by_cases h : j = i
  · simp [h,delta,Matrix.one_apply,Complex.real_smul]
  · simp [h,Ne.symm h,delta,Matrix.one_apply]

theorem readout_kernel [Nonempty T] (F : RowRule (T × T) (n+1)) :
    ∃ (D : Fin F.size × T → CMatrix (Words n T)) (v : Fin F.size × T → T → ℂ),
      (∀ z, 0 ≤ D z) ∧ (∀ z, weight (v z) = 1) ∧
      ∑ z, ray (v z) ⊗ₖ D z =
        (Fintype.card T : ℝ) • (1 : CMatrix (T × Words n T)) + aligned T n := by
  let x := fun z : Fin F.size × T => fun i => F.sample z.1 (z.2,i)
  choose v hv hr using fun z => normalize_ray (x z)
  let w := fun r => radialWeight (T × T) (n+1) * F.weight r
  let D := fun z : Fin F.size × T =>
    w z.1 • lengthSq (x z) • collectiveEffect n (F.sample z.1)
  have hd (z : Fin F.size × T) : 0 ≤ D z :=
    smul_nonneg (mul_nonneg (radialWeight_nonneg _ _) (F.weight_nonneg _))
      (smul_nonneg (lengthSq_nonneg _) (Matrix.posSemidef_conjTranspose_mul_self _).nonneg)
  refine ⟨D,v,hd,hv,?_⟩
  rw [← marked_symbol F,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [D,kronecker_smul,← smul_kronecker _ (ray _) _,hr]
  ext ⟨i,u⟩ ⟨j,y⟩
  simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    transpose_apply,x,← Finset.sum_mul,← Finset.smul_sum,gram_row,w,smul_mul_assoc]

end QuantumSwitch.Accuracy.Optimal.Shared
