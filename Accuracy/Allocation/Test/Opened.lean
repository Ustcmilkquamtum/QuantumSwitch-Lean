import Accuracy.Allocation.Test.Coefficient
import Accuracy.Allocation.Test.Variance

/-! # The retained-input estimate with dimension-free error (alloc-open) -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem opened_entry (C : Layout I T) (Q : SlotsMap I T H) (d : Color)
    (j : H.J) (w : H.P I j) (i u r l : I) :
    (h C Q d j - shared (g C Q d j)) ((i,u),w) (r,l) =
      bellScale I * (bellScale I * coeff C Q d i j w l (r,u)) := by
  by_cases hrl : r = l <;>
    simp [h,retained,opened,shared,g,flag,inserted,raw,coeff,hrl,amp,put,mul_sub]

theorem open_mass (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (j : H.J) :
    mass (h C Q d j - shared (g C Q d j)) =
      ∑ i, ‖bellScale I‖^2 * ∑ w, ∑ l, ‖bellScale I‖^2 * ∑ a, ‖coeff C Q d i j w l a‖^2 := by
  rw [mass_abs,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [swap_sum]
  refine sum_congr rfl fun w _ => ?_
  conv_lhs =>
    arg 2
    ext u
    rw [Fintype.sum_prod_type,swap_sum]
  rw [swap_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [swap_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  simp only [opened_entry,norm_mul,mul_pow]

theorem open_estimate [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) :
    ∑ j, mass (h C Q d j - shared (g C Q d j)) ≤ 16 * N * ε := by
  simp only [open_mass]
  exact avg_bound (H := H) (coeff_bound hs hQ hpos C hA d)

end QuantumSwitch.Accuracy.Allocation.Test
