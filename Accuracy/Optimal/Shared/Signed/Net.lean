import Accuracy.Optimal.Shared.Signed.Probe

/-! # Extending quadratic bounds from two finite direction nets -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {X Y : Type} [Fintype X] [Fintype Y]

def applied (u : Y → ℂ) : CMatrix Y →ₗ[ℝ] Vec Y where
  toFun M := WithLp.toLp 2 (M *ᵥ u)
  map_add' A B := by rw [Matrix.add_mulVec]; rfl
  map_smul' r A := by rw [Matrix.smul_mulVec]; rfl

theorem applied_sq (u : Y → ℂ) (M : CMatrix Y) :
    ‖applied u M‖^2 = energy (Mᴴ*M) u := by
  classical
  rw [energy_gram]
  exact (lengthSq_norm _).symm

theorem net_apply {s : Finset (Vec X)} (hs : TestNet s) (L : Vec X →ₗ[ℝ] Vec Y)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ x : s, ‖L x‖ ≤ t) (x : Vec X) (hx : ‖x‖ = 1) :
    ‖L x‖ ≤ 2*t := by
  let F := L.toContinuousLinearMap
  have he : ‖F‖ ≤ t + ‖F‖ * (1/4) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    obtain ⟨y,hy,hvy⟩ := hs.cover v hv
    have hd := (F.le_opNorm (v-y)).trans (mul_le_mul_of_nonneg_left hvy (norm_nonneg F))
    rw [map_sub] at hd
    exact (norm_le_norm_sub_add (F v) (F y)).trans
      (by rw [add_comm]; exact add_le_add (h ⟨y,hy⟩) hd)
  refine (F.le_opNorm x).trans ?_
  rw [hx,mul_one]
  linarith

theorem energy_order {A B : CMatrix Y} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ v, energy A v ≤ energy B v) : A ≤ B := by
  refine form_order ha.posSemidef.isHermitian hb.posSemidef.isHermitian fun v => ?_
  refine Complex.le_def.mpr ⟨h v,?_⟩
  have hi := (Complex.le_def.mp (ha.posSemidef.dotProduct_mulVec_nonneg v)).2
  have hj := (Complex.le_def.mp (hb.posSemidef.dotProduct_mulVec_nonneg v)).2
  exact hi.symm.trans hj

theorem net_order {s : Finset (Vec X)} (hs : TestNet s)
    (L : Vec X →ₗ[ℝ] Vec X →ₗ[ℝ] CMatrix Y) {H : CMatrix Y} (hp : 0 ≤ H)
    (h : ∀ v w : s, (L v w)ᴴ * L v w ≤ H)
    (x y : Vec X) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (L x y)ᴴ * L x y ≤ (16:ℝ) • H := by
  refine energy_order (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
    (smul_nonneg (by norm_num) hp) fun u => ?_
  have hh : 0 ≤ energy H u :=
    (Complex.le_def.mp (hp.posSemidef.dotProduct_mulVec_nonneg u)).1
  have he (v w : s) : ‖applied u (L v w)‖ ≤ Real.sqrt (energy H u) := by
    apply Real.le_sqrt_of_sq_le
    rw [applied_sq]
    exact energy_mono (h v w) u
  have hb (v : s) : ‖applied u (L v y)‖ ≤ 2 * Real.sqrt (energy H u) :=
    net_apply hs ((applied u).comp (L v)) (Real.sqrt_nonneg _) (he v) _ hy
  have hc : ‖applied u (L x y)‖ ≤ 2 * (2 * Real.sqrt (energy H u)) :=
    net_apply hs ((applied u).comp (L.flip y)) (by positivity) hb _ hx
  rw [← applied_sq,energy_scalar]
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hh]
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
