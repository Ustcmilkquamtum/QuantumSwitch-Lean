import QuantumSwitch.Haar.Dual.Representation
import QuantumSwitch.Haar.Dual.Mixed

/-!
# The mixed twirl as a unitary integral

Partial transposition moves the action on the distinguished letter
to the conjugate representation. The trace-free projection commutes
with that action.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem gamma_arms :
    Γ T (n+1) = ∑ r, arm T n r * (arm T n r)ᴴ := by
  rw [← assembly_output]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact sum_congr rfl fun _ _ => rfl

theorem Q_rho (U : Matrix.unitaryGroup T ℂ) : Commute (Q T n) (rho n U) := by
  apply Port.kernel_commute
  cases n with
  | zero => simp [Γ]
  | succ n =>
    unfold Commute SemiconjBy
    simp only [gamma_arms, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_assoc, arm_rho, ← Matrix.mul_assoc, ← rho_arm, Matrix.mul_assoc]

theorem flip_orbit (X : CMatrix (Words (n+1) T)) (U : Matrix.unitaryGroup T ℂ) :
    flip (leg (Yoshida.orbit X U)) = rho n U * flip (leg X) * (rho n U)ᴴ := by
  change flip (leg (rep (n+1) U * X * (rep (n+1) U)ᴴ)) = _
  rw [map_mul leg, map_mul leg, leg_star, leg_rep]
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [flip_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, rho_apply, Matrix.kroneckerMap_apply, star_mul, star_star,
    Finset.sum_mul]
  conv_lhs =>
    arg 2; ext c
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun c _ => sum_congr rfl fun w _ => ?_
  ring

def turn (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    CMatrix (Words (n+1) T) →ₗ[ℂ] CMatrix (Space T n) :=
  flip.comp leg.toLinearMap

variable [Nonempty T]

theorem rho_integrable (M : CMatrix (Space T n)) :
    Integrable (fun U => rho n U * M * (rho n U)ᴴ) unitaryHaarMeasure := by
  have h := (turn T n).toContinuousLinearMap.integrable_comp
    (Yoshida.orbit_integrable (leg.symm (flip M)))
  change Integrable (fun U => flip (leg (Yoshida.orbit (leg.symm (flip M)) U))) _ at h
  simpa only [flip_orbit, AlgEquiv.apply_symm_apply, flip_flip] using h

theorem mixed_integral (M : CMatrix (Space T n)) :
    mixed M = ∫ U, rho n U * M * (rho n U)ᴴ ∂unitaryHaarMeasure := by
  have h := (turn T n).toContinuousLinearMap.integral_comp_comm
    (Yoshida.orbit_integrable (leg.symm (flip M)))
  change (∫ U, flip (leg (Yoshida.orbit (leg.symm (flip M)) U)) ∂unitaryHaarMeasure) =
    mixed M at h
  simpa only [flip_orbit, AlgEquiv.apply_symm_apply, flip_flip] using h.symm

theorem mixed_Q_left (M : CMatrix (Space T n)) :
    mixed (Q T n * M) = Q T n * mixed M := by
  let L : CMatrix (Space T n) →ₗ[ℂ] CMatrix (Space T n) :=
    { toFun X := Q T n * X
      map_add' _ _ := Matrix.mul_add _ _ _
      map_smul' _ _ := Matrix.mul_smul _ _ _ }
  rw [mixed_integral, mixed_integral]
  have h := L.toContinuousLinearMap.integral_comp_comm (rho_integrable M)
  change (∫ U, Q T n * (rho n U * M * (rho n U)ᴴ) ∂unitaryHaarMeasure) = _ at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with U
  rw [← Matrix.mul_assoc, ← (Q_rho U).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem mixed_Q :
    mixed (Q T n) = Q T n := by
  rw [mixed_integral]
  have h (U : Matrix.unitaryGroup T ℂ) : rho n U * Q T n * (rho n U)ᴴ = Q T n := by
    rw [← (Q_rho U).eq, Matrix.mul_assoc, rho_unitary, Matrix.mul_one]
  simp [h]

end QuantumSwitch.Haar.Dual
