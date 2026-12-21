import Accuracy.Optimal.Precision.BellPrice.Spread

/-! # Squared masses under a finite family of static maps -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

namespace Film
variable [NeZero k] {X Y : Type} [Fintype X] [Fintype Y]

theorem cost_mono {M N : CMatrix X} (h : M ≤ N) (u : Film k K X) :
    (u.duet (act M u)).re ≤ (u.duet (act N u)).re := by
  refine le_trans (le_of_eq (integral_re (u.integrable_pair (act M u))).symm)
    (le_trans ?_ (le_of_eq (integral_re (u.integrable_pair (act N u)))))
  exact integral_mono (u.integrable_pair (act M u)).re (u.integrable_pair (act N u)).re
    fun w => energy_mono h (u w)

theorem cost_mass (A : Matrix Y X ℂ) (u : Film k K X) :
    (u.duet (act (Aᴴ * A) u)).re = (act A u).mass := by
  rw [← compose,duet_act,Matrix.conjTranspose_conjTranspose,duet_self,Complex.ofReal_re]

theorem cost_total {I : Type} [Fintype I] {T : I → Register}
    (A : (i : I) → Matrix (T i) X ℂ)
    {M : CMatrix X} (h : ∑ i, (A i)ᴴ * A i ≤ M) (u : Film k K X) :
    ∑ i, (act (A i) u).mass ≤ (u.duet (act M u)).re := by
  have h' := cost_mono h u
  rw [act_sum,duet_sum_right,Complex.re_sum] at h'
  simpa only [cost_mass] using h'

theorem ordinary_cost (M : CMatrix X) (u : Film k K X) (h : u.mass ≤ 1) :
    (u.duet (act M u)).re ≤ Real.sqrt (act M u).mass := by
  refine (Complex.re_le_norm _).trans ?_
  exact (Real.le_sqrt (norm_nonneg _) (act M u).mass_nonneg).mpr ((u.duet_sq _).trans
    (mul_le_of_le_one_left (act M u).mass_nonneg h))

end Film


end QuantumSwitch.Accuracy.Optimal.Precision
