import Accuracy.Optimal.Moments.DiagonalColumn
import Accuracy.Optimal.Moments.Reversible
import Accuracy.Optimal.Moments.HighColumn

/-! # The common cost of a matrix or a full column -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

variable [NeZero k] {j : ℕ}

def toll (k j : ℕ) (B w : ℝ) := 1024 * (j:ℝ)^2 * (w + Real.exp (64*k-j)*B)

theorem toll_le {w : ℝ} (_hj : k ≤ j) (hw : 0 ≤ w) (hb : 0 ≤ B) :
    264*(j:ℝ)^2*w + 1024*(j:ℝ)^2*Real.exp (-(j:ℝ))*(overhead k * B) ≤
      toll k j B w := by
  unfold toll
  rw [sub_eq_add_neg,Real.exp_add]
  have he := mul_le_mul_of_nonneg_right (fee_le (k := k))
    (show 0 ≤ (j:ℝ)^2*Real.exp (-(j:ℝ))*B by positivity)
  linarith only [he,mul_nonneg (sq_nonneg (j:ℝ)) hw]

theorem fee_large (k : ℕ) : 1 ≤ overhead k := (one_le_pow₀ (by norm_num)).trans (fee_ge k)

theorem Law.unified {R : WordAct (Data k) X} {F : Sample k → CMatrix X}
    (h : Law R F) (hl : 1 ≤ ℓ) (a b : Bit) (r : Bool)
    (v : Fin k × X → ℂ) (hj : k ≤ j) (hv : weight v ≤ B)
    (he : ∀ G : CMatrix (Data k), Tested ℓ G →
      energy ((R.left (Fin k)).act G⁻¹) v ≤ B) :
    weight (R.grid a b r *ᵥ v) ≤ (den ℓ a b)^2 * toll k j B (weight v) := by
  have hk : 1 ≤ (j:ℝ) := by exact_mod_cast (NeZero.one_le.trans hj)
  have hb := (weight_nonneg _).trans hv
  refine (h.grid_bound hl a b r v (t := j) (by exact_mod_cast hj) hv he).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (toll_le hj (weight_nonneg v) hb)) (sq_nonneg _))
  refine add_le_add le_rfl ?_
  have hp : 0 ≤ overhead k := zero_le_one.trans (fee_large k)
  have hs := one_le_pow₀ (n := 2) hk
  gcongr
  linarith

namespace Axes
variable (u : Axes k) (v : Tape k n × X → ℂ) (hl : 1 ≤ ℓ)
  (he : ∀ G : CMatrix (Data k), Admissible ℓ G → energy (u.act n X G) v ≤ B)

include he hl in
theorem control_count : u.countWeight (ℓ^2) v ≤ B := by
  have h := he _ (admit_scalar (k := k) (by linarith : 0 < ℓ))
  rw [countWeight_eq]
  simpa only [act,represent_add,represent_one,← Complex.coe_smul,place_scale,place_one] using h

include he hl in
theorem control_shear {c e : Bit} (hne : c ≠ e) :
    Column.Shears (u.transfer n X c e) v (ℓ^2) B := by
  intro z
  refine ⟨_,u.transfer_flow n X c e hne z,fun t ht => ?_⟩
  have h := he _ (admit_shear (by linarith : 0 < ℓ) hne (array z) ht)
  let R := (u.rep n).right X
  let g := 1+t • off c e (array z)
  change energy (R.act (gᴴ*g)) v ≤ B at h
  rw [← R.mul,← R.adj,energy_gram] at h
  exact h

end Axes

end QuantumSwitch.Accuracy.Optimal.Moments
