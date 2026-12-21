import Accuracy.Optimal.Shared.ColumnMove
import Accuracy.Optimal.Shared.ColumnJoin
import Accuracy.Optimal.Shared.RetireRule

/-! # The commutator form on the output column -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
open Young Lower Moments

variable {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] {n : ℕ}

theorem kernel_expansion (n : ℕ) {v : T → ℂ} (hv : weight v = 1) (M : CMatrix D) :
    Column.kernel (moveSum n v M) =
      ∑ s : Fin n,
        (join3 (Score.port (1 : CMatrix T) s) (atSite s (M*Mᴴ)) -
          (1 : CMatrix T) ⊗ₖ oneSite s (ray v) (Mᴴ*M)) := by
  ext ⟨i,u,x⟩ ⟨j,z,y⟩
  rw [Column.kernel,Matrix.of_apply,moveSum_lie n hv,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.sub_apply,Matrix.sub_apply,join3_entry]
  by_cases h : i = j <;>
    simp only [h,port_entry,oneSite,Matrix.kroneckerMap_apply,Matrix.one_apply,
      ite_true,ite_false,one_mul,zero_mul,Matrix.zero_apply]

theorem gram_bound (M : CMatrix D) :
    M*Mᴴ ≤ ‖M‖^2 • (1 : CMatrix D) := by
  rw [← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
      (Matrix.posSemidef_self_mul_conjTranspose _).nonneg]
  exact (norm_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose,sq])

theorem debit_nonneg (s : Fin n) (v : T → ℂ) (M : CMatrix D) :
    0 ≤ (1 : CMatrix T) ⊗ₖ oneSite s (ray v) (Mᴴ*M) := by
  have h := (site_psd s (ray_nonneg v)).posSemidef.kronecker
    (site_psd s (Matrix.posSemidef_conjTranspose_mul_self M).nonneg).posSemidef
  exact (Matrix.PosSemidef.one.kronecker h).nonneg

theorem kernel_le [Nonempty T] (n : ℕ) {v : T → ℂ} (hv : weight v = 1) (M : CMatrix D) :
    Column.kernel (moveSum n v M) ≤
      ‖M‖^2 • join3 (aligned T n) (1 : CMatrix (Words n D)) := by
  rw [kernel_expansion n hv,← port_sum,← join3_sum,Finset.smul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  refine le_trans (sub_le_self _ (debit_nonneg s v M)) ?_
  rw [← join3_smul_right]
  apply join3_mono_right (port_nonneg s)
  have h := site_mono s (gram_bound M)
  rwa [site_smul,site_one] at h

theorem kernel_compressed [Nonempty T] (n h : ℕ) (hh : 0 < h)
    {v : T → ℂ} (hv : weight v = 1) (M : CMatrix D) :
    let P := (1 : CMatrix T) ⊗ₖ cap T D n h
    Pᴴ * Column.kernel (moveSum n v M) * P ≤
      (‖M‖^2 * (Fintype.card T + (h : ℝ))) • (1 : CMatrix (T × Sectors n T D)) := by
  intro P
  refine le_trans (form_mono (kernel_le n hv M) P) ?_
  have hp : Pᴴ = P := by unfold P; rw [conjTranspose_kronecker,conjTranspose_one,cap_adjoint]
  rw [hp]
  unfold P
  rw [join3_cap,Matrix.mul_smul,Matrix.smul_mul,join3_mul,join3_mul,
    Matrix.one_mul,Matrix.one_mul,← smul_smul]
  refine smul_le_smul_of_nonneg_left ?_ (sq_nonneg _)
  have he := join3_mono (aligned_le T n h hh)
    (zero_le_one : (0 : CMatrix (Words n D)) ≤ 1)
  rwa [join3_smul,join3_one] at he

theorem kernel_energy [Nonempty T] {h : ℕ} (hh : 0 < h)
    {v : T → ℂ} (hv : weight v = 1) (M : CMatrix D) (ξ : T × Sectors n T D → ℂ)
    (hc : ((1 : CMatrix T) ⊗ₖ cap T D n h) *ᵥ ξ = ξ) :
    (overlap ξ (Column.kernel (moveSum n v M) *ᵥ ξ)).re ≤
      ‖M‖^2 * (Fintype.card T + (h : ℝ)) * weight ξ := by
  have he := energy_mono (kernel_compressed n h hh hv M) ξ
  rw [← energy_pull,hc] at he
  refine he.trans_eq ?_
  rw [energy,smul_mulVec,one_mulVec,overlap]
  simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
  rw [Complex.real_smul,Complex.re_ofReal_mul]
  rw [show (∑ i, starRingEnd ℂ (ξ i) * ξ i) = (weight ξ : ℂ) from overlap_self ξ,
    Complex.ofReal_re]

end QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
