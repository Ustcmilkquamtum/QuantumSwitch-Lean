import Accuracy.Optimal.Shared.Auxiliary.ReleaseRate
import Accuracy.Optimal.Shared.DirectionAverage

/-!
# The exponential of the occupation operator

On each exact set of occupied sites the generator acts by the cardinality
of that set. Summing the exponential over these projections identifies the
operator used in the pullback with the exponential in Lemma S5.6.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem occupied_site {P : CMatrix T} (hp : IsStarProjection P)
    (s : Finset (Fin n)) (j : Fin n) :
    atSite j P * occupation s P = if j ∈ s then occupation s P else 0 := by
  rw [atSite,occupation,masked_mul_compl,Words.tensor_mul]
  split
  next hj =>
    congr 1
    funext i
    by_cases h : i = j
    · subst i; simp [hj,hp.isIdempotentElem.eq]
    · simp [h]
  next hj =>
    ext u v
    rw [Words.tensor_entry,Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [hj,Matrix.mul_sub,hp.isIdempotentElem.eq])

theorem occupied_eigen {P : CMatrix T} (hp : IsStarProjection P)
    (s : Finset (Fin n)) :
    collectiveOp n P * occupation s P = (s.card:ℝ) • occupation s P := by
  rw [collectiveOp,Matrix.sum_mul]
  simp only [occupied_site hp,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_smul_eq_nsmul]

theorem exp_eigen {A P : CMatrix T} {u : ℝ} (h : A * P = u • P) :
    NormedSpace.exp A * P = Real.exp u • P := by
  have hp (n : ℕ) : A^n * P = u^n • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,h,smul_smul,pow_succ]
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A).mul_right P
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) u).smul_const P
  rw [Real.exp_eq_exp_ℝ]
  refine h₁.tsum_eq.symm.trans (Eq.trans ?_ h₂.tsum_eq)
  exact tsum_congr fun i => by rw [Matrix.smul_mul,hp,smul_smul,smul_eq_mul]

theorem occupation_exp (n : ℕ) {w : T → ℂ} (hw : lengthSq w = 1) (θ : ℝ) :
    NormedSpace.exp (θ • collectiveOp n (ray w)) = wordPower n (boost w θ) := by
  have hp : IsStarProjection (ray w) := by
    rw [ray_eq_axis,hw,one_smul]
    exact axis_proj _
  have hb : boost w θ = Real.exp θ • ray w + (1 - ray w) := by
    rw [boost,sub_smul,one_smul]
    abel
  rw [hb,wordPower_affine]
  conv_lhs => rw [← Matrix.mul_one (NormedSpace.exp _),← occupation_sum n (ray w),Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : (θ • collectiveOp n (ray w)) * occupation s (ray w) =
      (θ*s.card) • occupation s (ray w) := by
    rw [Matrix.smul_mul,occupied_eigen hp,smul_smul]
  rw [exp_eigen he,mul_comm θ,Real.exp_nat_mul]
  rfl

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
