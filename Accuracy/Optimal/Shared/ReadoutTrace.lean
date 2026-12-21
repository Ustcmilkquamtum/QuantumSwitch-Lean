import Accuracy.Optimal.Shared.ReadoutKernel

/-! # Normalization of the marked collective measurement -/

open Matrix QIT
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Moments

variable {T Ω : Type} [Fintype T] [DecidableEq T] [Fintype Ω] {n : ℕ}

theorem site_trace (s : Fin n) :
    ∑ i : T, atSite s (Matrix.single i i 1) = (1 : CMatrix (Words n T)) := by
  ext u v
  have he := congrArg (fun M => M (u s) (v s)) (Matrix.sum_single_one (m:=T) (α:=ℂ))
  rw [Matrix.sum_apply] at he
  conv_rhs => rw [← ColumnSite.site_one s]
  simp only [Matrix.sum_apply,atSite_entry,← Finset.sum_mul,he]

theorem aligned_trace (u v : Words n T) :
    ∑ i : T, aligned T n (i,u) (i,v) = (n:ℂ) * (1 : CMatrix (Words n T)) u v := by
  simp only [aligned,Matrix.of_apply,collectiveOp,Matrix.sum_apply]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_apply,site_trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp

omit [DecidableEq T] in
theorem ray_trace {v : T → ℂ} (hv : weight v = 1) : ∑ i, ray v i i = 1 := by
  have he : (lengthSq v : ℂ) = 1 := by exact_mod_cast (show lengthSq v = 1 from hv)
  rw [lengthSq_inner] at he
  exact (dotProduct_comm _ _).trans he

theorem readout_trace (D : Ω → CMatrix (Words n T)) (v : Ω → T → ℂ)
    (hu : ∀ z, weight (v z) = 1)
    (he : ∑ z, ray (v z) ⊗ₖ D z =
      (Fintype.card T : ℝ) • (1 : CMatrix (T × Words n T)) + aligned T n) :
    ∑ z, D z = ((Fintype.card T : ℝ)^2 + n) • 1 := by
  ext u w
  have h := congrArg (fun M => ∑ i : T, M (i,u) (i,w)) he
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.smul_apply,
    Finset.sum_add_distrib,aligned_trace] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_mul,ray_trace (hu _),one_mul] at h
  rw [Matrix.sum_apply,h]
  by_cases h' : u = w <;> simp [Matrix.one_apply,Complex.real_smul,sq,h']

theorem normalized_kraus {X : Type} [Fintype X] [DecidableEq X]
    {a : ℝ} (ha : 0 < a) (D : Ω → CMatrix X) (hd : ∀ z, 0 ≤ D z)
    (ht : ∑ z, D z = a • 1) :
    ∃ K : Ω → CMatrix X, (∑ z, (K z)ᴴ * K z = 1) ∧ ∀ z, a • ((K z)ᴴ * K z) = D z := by
  let K := fun z => CFC.sqrt (a⁻¹ • D z)
  have hk (z : Ω) : (K z)ᴴ * K z = a⁻¹ • D z := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _
      (smul_nonneg (inv_nonneg.mpr ha.le) (hd z))]
  refine ⟨K,?_,fun z => ?_⟩
  · simp only [hk,← Finset.smul_sum,ht,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  · rw [hk,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

end QuantumSwitch.Accuracy.Optimal.Shared
