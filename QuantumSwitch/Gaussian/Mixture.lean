import QuantumSwitch.Gaussian.Products
import QuantumSwitch.Gaussian.LowerSingular
import QuantumSwitch.Gaussian.OperatorNet

/-! # A single net controls every linear combination of the environment blocks -/

open QIT Matrix MeasureTheory Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype R]

def mix (W : StiefelArray K R) (u : R → ℂ) := ∑ i, u i • opBlock W i

theorem mix_apply (W : StiefelArray K R) (u : R → ℂ) (b a : K) :
    mix W u b a = ∑ i, u i * W (b,i) a := by
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,opBlock,Matrix.of_apply]

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem mix_mul (W : StiefelArray K R) (u : R → ℂ) (A : Matrix K K ℂ) :
    mix (W * A) u = mix W u * A := by
  ext b a
  simp only [mix_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

def mixLinear (W : StiefelArray K R) : Vec R →ₗ[ℂ] Matrix K K ℂ where
  toFun u := mix W u.ofLp
  map_add' u v := by
    ext b a
    simp [mix_apply,add_mul,sum_add_distrib]
  map_smul' c u := by
    ext b a
    simp [mix_apply,Finset.mul_sum,mul_assoc]

def mixing (W : StiefelArray K R) : Vec R →L[ℂ] Matrix K K ℂ :=
  (mixLinear W).toContinuousLinearMap

theorem mix_bound (W : StiefelArray K R) (u : R → ℂ) :
    ‖mix W u‖^2 ≤ ‖mixing W‖^2 * lengthSq u := by
  rw [lengthSq_norm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((mixing W).le_opNorm (WithLp.toLp 2 u)) 2

omit [DecidableEq K] in
theorem mix_preserving (K : Type) [Fintype K] (u : Vec R) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun x : Draw K R => entries (mix (array x) u.ofLp))
      (standard ((K × R) × K)) (standard (K × K)) := by
  let e : (K × R) × K ≃ (K × K) × R := {
    toFun := fun p => ((p.1.1,p.2),p.1.2)
    invFun := fun q => ((q.1.1,q.2),q.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := (rows (K × K) _ (unit_length hu)).comp (reindex e)
  convert h using 1
  funext x p
  rw [entries,mix_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem mix_tail (K R : Type) [Fintype K] [DecidableEq K] [Fintype R] {t : ℝ} (ht : 0 ≤ t) :
    (standard ((K × R) × K)).real {x | 4*t < ‖mixing (array x)‖} ≤
      9^(2*Fintype.card R + (2*Fintype.card K + 2*Fintype.card K)) * Real.exp (-t^2) := by
  obtain ⟨s,hs,hsize⟩ := vec_net R
  let bad := fun u : Vec R => {x : Draw K R | 2*t < ‖mix (array x) u.ofLp‖}
  refine le_trans (union_bound (s := s) bad ?_
    (b := 9^(2*Fintype.card K + 2*Fintype.card K) * Real.exp (-t^2)) ?_) ?_
  · intro x h
    have hh := hs.bound (mixing (array x)) (t := 2*t) (by positivity)
      (fun u hu => le_of_not_gt (h u hu))
    exact not_lt.mpr (hh.trans_eq (by ring))
  · intro u hu
    exact (pull_le (mix_preserving K u (hs.unit _ hu)) _).trans (op_tail K K ht)
  rw [pow_add (9:ℝ) (2*Fintype.card R),mul_assoc]
  have hs' : (s.card : ℝ) ≤ 9^(2*Fintype.card R) := by exact_mod_cast hsize
  exact mul_le_mul_of_nonneg_right hs' (by positivity)

end QuantumSwitch.Gaussian
