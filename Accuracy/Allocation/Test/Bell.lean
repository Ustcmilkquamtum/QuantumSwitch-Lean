import Accuracy.Allocation.Signals
import Accuracy.Allocation.Test.Selection
import Mathlib.Algebra.Order.Chebyshev

/-! # Coefficients on normalized Bell inputs -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I]

theorem bell_real : star (bellScale I) = bellScale I := by
  simp [bellScale]

theorem bell_square : bellScale I * bellScale I = (Fintype.card I : ℂ)⁻¹ := by
  rw [bellScale,← _root_.mul_inv,← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

theorem bell_norm : ‖bellScale I‖^2 = (Fintype.card I : ℝ)⁻¹ := by
  rw [← norm_pow,pow_two,bell_square,norm_inv,Complex.norm_natCast]

theorem mean_sq (x : I → ℂ) :
    ‖bellScale I * ∑ i, bellScale I * x i‖^2 ≤ (∑ i, ‖x i‖^2) / Fintype.card I := by
  rw [← mul_sum,← mul_assoc,bell_square,norm_mul,norm_inv,Complex.norm_natCast,
    ← div_eq_inv_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)) _).trans ?_
  simpa only [card_univ] using
    sum_div_card_sq_le_sum_sq_div_card (s := univ) (f := fun i => ‖x i‖)

variable {H : History} {T : Register} {Q : SlotsMap I T H}

theorem ket_mass {X : Type} [Fintype X] [DecidableEq X] (x : X) :
    mass (Matrix.single x () 1) = 1 := by
  simp [mass,conjTranspose_single]

theorem data_bound [DecidableEq I] [Nonempty I] (C : Layout I T) (d : Color) (L : ℝ)
    (hs : ∀ i, ∑ j, ∑ w, ‖Q j w (Matrix.single (C.D d i) C.s 1)
      (0,C.D d i) (0,C.s)‖^2 ≤ L) :
    ∑ j, mass (a C Q d j) ≤ L := by
  let x := fun (i : I) (j : H.J) (w : H.P I j) =>
    Q j w (Matrix.single (C.D d i) C.s 1) (0,C.D d i) (0,C.s)
  calc
    _ ≤ ∑ j, ∑ w, (∑ i, ‖x i j w‖^2) / (Fintype.card I:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [mass_abs,Fintype.sum_prod_type]
      refine sum_le_sum fun w _ => ?_
      rw [Fintype.sum_unique]
      exact mean_sq (fun i => x i j w)
    _ = (∑ i, ∑ j, ∑ w, ‖x i j w‖^2) / Fintype.card I := by
      simp only [← sum_div]
      congr 1
      rw [sum_comm (f := fun i j => ∑ w, ‖x i j w‖^2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ L := by
      rw [div_le_iff₀ (by positivity)]
      exact (sum_le_sum (s := univ) fun i _ => hs i).trans_eq
        (by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm])

end QuantumSwitch.Accuracy.Allocation.Test
