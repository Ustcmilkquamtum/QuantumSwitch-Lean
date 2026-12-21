import Accuracy.Optimal.Shared.MaskAction
import Accuracy.Optimal.Shared.SphereNegative

/-! # The finite angular test and its exact unweighted effect -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n R : ℕ}

def lossFactor (R : ℕ) (η : ℝ) (w v : T → ℂ) : ℝ :=
  Real.exp (-4 * η * R * ‖star w ⬝ᵥ v‖^2)

omit [DecidableEq T] [Nonempty T] in
theorem lossFactor_nonneg (R : ℕ) (η : ℝ) (w v : T → ℂ) :
    0 ≤ lossFactor R η w v := (Real.exp_pos _).le

theorem SphereRule.negative (F : SphereRule T n (3*R))
    (s : Finset (Fin n)) (hs : s.card = R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (hr : Fintype.card T ≤ R) :
    symDimension (Fintype.card T) R •
      (∑ j, F.weight j • (lossFactor R η w (F.sample j) • masked s (ray (F.sample j)))) ≤
       masked s (damp w η) * subsetSym (wires T n) s := by
  subst R
  have hp := (symDimension_pos (Fintype.card_pos (α := T)) s.card).le
  have h1 : (∑ j, F.weight j • (lossFactor s.card η w (F.sample j) • masked s (ray (F.sample j)))) ≤
      ∑ j, F.weight j • (angularPenalty (3*s.card) η w (F.sample j) • masked s (ray (F.sample j))) := by
    refine Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left ?_ (F.weight_nonneg j)
    exact smul_le_smul_of_nonneg_right (angularPenalty_lower hw (F.unit j) ha hb _)
      (masked_pos s (ray_nonneg _))
  rw [F.penalty] at h1
  have h2 := smul_le_smul_of_nonneg_left
    (h1.trans (sphere_negative s F.anchor hw ha hb hr)) hp
  rw [← Matrix.smul_mul,← Matrix.mul_smul,masked_direction_mean,
    masked_sym_root s (damp_posDef hw ha (by linarith)).posSemidef.nonneg] at h2
  exact h2

end QuantumSwitch.Accuracy.Optimal.Shared
