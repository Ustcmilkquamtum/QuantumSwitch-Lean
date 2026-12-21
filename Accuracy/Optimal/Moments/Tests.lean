import Accuracy.Optimal.Moments.Tilts
import QuantumSwitch.Gaussian.OperatorNet
import Accuracy.Optimal.Shared.CollectiveLaplace

/-! # Finite probes of the two diagonal and two off-diagonal symbols -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Gaussian Lower Lower.Frame Shared
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] {k : ℕ}

theorem net_real {s : Finset (Vec I)} (hs : TestNet s)
    (z : Vec I) {t : ℝ} (ht : 0 ≤ t) (h : ∀ x ∈ s, (⟪x,z⟫_ℂ).re ≤ t) :
    ‖z‖ ≤ 2*t := by
  by_cases hz : z = 0
  · subst z; simp; positivity
  obtain ⟨y,hy,hzy⟩ := hs.cover (NormedSpace.normalize z) (NormedSpace.norm_normalize hz)
  have hf := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) (NormedSpace.normalize z-y) z).trans
      (mul_le_mul_of_nonneg_right hzy (norm_nonneg _)))
  have h0 : ⟪NormedSpace.normalize z,z⟫_ℂ = (‖z‖ : ℂ) := by
    rw [NormedSpace.normalize,← Complex.coe_smul,inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp [sq,hz]
  rw [inner_sub_left,h0,Complex.sub_re,Complex.ofReal_re] at hf
  linarith [h y hy]

def portion (B : CMatrix (Data k)) (c e : Bit) := (inc k c)ᴴ * B * inc k e

theorem portion_entry (B : CMatrix (Data k)) (c e : Bit) (i j : Fin k) :
    portion B c e i j = B (c,i) (e,j) := by
  simp [portion,inc,Matrix.mul_apply,ite_mul]

theorem portion_diag {s : Finset (Vec (Fin k))} (hs : TestNet s)
    {B : CMatrix (Data k)} (hb : B.PosSemidef) (c : Bit) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v ∈ s, (⟪v,action (portion B c c) v⟫_ℂ).re ≤ t) :
    ‖portion B c c‖ ≤ 4*t := by
  have hq : (portion B c c).PosSemidef := hb.conjTranspose_mul_mul_same _
  let R := CFC.sqrt (portion B c c)
  have hR : Rᴴ * R = portion B c c := by
    rw [show Rᴴ = R from (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hq.nonneg
  have hp : ‖R‖ ≤ 2*Real.sqrt t := by
    apply hs.bound (action R) (Real.sqrt_nonneg _)
    intro v hv
    specialize h v hv
    rw [EuclideanSpace.inner_eq_star_dotProduct,action_apply,← hR,dotProduct_comm] at h
    change (overlap v.ofLp ((Rᴴ*R) *ᵥ v.ofLp)).re ≤ t at h
    rw [← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
      overlap_self,Complex.ofReal_re] at h
    apply Real.le_sqrt_of_sq_le
    exact (weight_l2 (R *ᵥ v.ofLp)).le.trans h
  have hh := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [← hR,Matrix.l2_opNorm_conjTranspose_mul_self]
  rw [mul_pow,Real.sq_sqrt ht] at hh
  linarith

theorem portion_cross {s : Finset (Vec (Fin k))} (hs : TestNet s)
    (B : CMatrix (Data k)) (c e : Bit) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v ∈ s, ∀ w ∈ s, (⟪v,action (portion B c e) w⟫_ℂ).re ≤ t) :
    ‖portion B c e‖ ≤ 4*t := by
  have he := hs.bound (action (portion B c e)) (t := 2*t) (by positivity)
    (fun w hw => net_real hs _ ht (fun v hv => h v hv w hw))
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at he
  exact he

namespace Axes
variable (u : Axes k)

theorem axis_inc (c : Bit) : u.axis c = inc k c *ᵥ u.dir c := by
  funext ⟨b,i⟩
  simp [axis,Matrix.mulVec,dotProduct,inc,ite_and,ite_mul,Finset.sum_ite_irrel]

theorem trace_line (B : CMatrix (Data k)) (c e : Bit) :
    (u.line c e * B).trace = overlap (u.dir e) (portion B e c *ᵥ u.dir c) := by
  rw [Matrix.trace_mul_comm,line,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  change overlap (u.axis e) (B *ᵥ u.axis c) = _
  rw [axis_inc,axis_inc,← Matrix.conjTranspose_conjTranspose (inc k e),← adjoint_pair,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,portion]

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
