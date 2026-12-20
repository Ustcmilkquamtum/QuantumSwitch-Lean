import Accuracy.Score.MatrixBounds
import Accuracy.Score.CutoffMass
import QuantumSwitch.Gaussian.WirtingerBasic

/-! # A dimension-uniform bound on the cutoff Gaussian score matrix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix MeasureTheory Metric QIT Gaussian TwoSided
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem reshape_single (i : I × I) (z : ℂ) :
    reshape I (Pi.single i z) = z • Matrix.single i.1 i.2 1 := by
  ext a b
  simp [array, Matrix.single_apply, Pi.single_apply, Prod.ext_iff, eq_comm]

omit [Nonempty I] in
theorem reshape_single_le (i : I × I) {z : ℂ} (h : ‖z‖ = 1) :
    ‖reshape I (Pi.single i z)‖ ≤ 1 := by
  rw [reshape_single, norm_smul, h, one_mul]
  exact single_contract _ _

namespace Cutoff
variable (u : Cutoff I)

theorem directional (x : I × I → ℂ) (i : I × I) {z : ℂ} (h : ‖z‖ = 1) :
    ‖fderiv ℝ u.g x (Pi.single i z)‖ ≤ (2 * root I)⁻¹ := by
  let A := reshape I
  have he := Complex.ofRealCLM.hasFDerivAt.comp x
    ((u.smooth.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt)
  change ‖fderiv ℝ (Complex.ofRealCLM ∘ u.F ∘ A) x _‖ ≤ _
  rw [he.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖((fderiv ℝ u.F (A x) (A (Pi.single i z)) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact ((fderiv ℝ u.F (A x)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (reshape_single_le i h)).trans
      (norm_fderiv_le_of_lipschitz ℝ u.lip))

theorem wir_bound (x : I × I → ℂ) (i : I × I) :
    ‖wir i u.g x‖ ≤ (2 * root I)⁻¹ := by
  rw [wir, norm_div, Complex.norm_ofNat]
  have h := norm_sub_le (fderiv ℝ u.g x (Pi.single i 1))
    (Complex.I * fderiv ℝ u.g x (Pi.single i Complex.I))
  rw [norm_mul, Complex.norm_I, one_mul] at h
  linarith [u.directional x i (norm_one (α := ℂ)), u.directional x i Complex.norm_I]

def grad (x : I × I → ℂ) : CMatrix I :=
  Matrix.of fun i j => wir (i,j) u.g x

def densityScore (x : I × I → ℂ) : CMatrix I :=
  u.g x • (array x)ᴴᵀ - u.grad x

theorem grad_bound (x : I × I → ℂ) :
    ‖u.grad x‖ ≤ root I / 2 := by
  have hp := root_pos I
  refine (opNorm_entries _ (by positivity) (fun i j => u.wir_bound x (i,j))).trans ?_
  have he : (Fintype.card I : ℝ) = root I ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [he]
  field_simp
  exact le_rfl

theorem score_bound (x : I × I → ℂ) (hx : x ∈ tsupport u.g) :
    ‖u.densityScore x‖ ≤ 16 * root I := by
  have hp := root_pos I
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul]
  have h : ‖(array x)ᴴᵀ‖ ≤ 14 * root I :=
    opNorm_transpose_le (by positivity) (by rw [l2_opNorm_conjTranspose]; exact u.norm_le x hx)
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (u.bound_g x)).trans h)
    (u.grad_bound x)).trans (by linarith)

theorem off (x : I × I → ℂ) (hx : x ∉ tsupport u.g) : u.densityScore x = 0 := by
  have h : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  ext i j
  simp [densityScore, grad, h, wir_off _ hx]

end Cutoff
end QuantumSwitch.Accuracy.Score
