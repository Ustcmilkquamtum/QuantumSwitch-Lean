import Accuracy.Allocation.Test.Outside

/-! # Averaging over the two Bell indices without a dimension loss -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem swap_sum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    (∑ x, ∑ y, f x y) = ∑ y, ∑ x, f x y := sum_comm

omit [DecidableEq I] in
theorem leak_mass (C : Layout I T) (d : Color) (Q : SlotsMap I T H) (j : H.J) :
    mass (opened C Q d j - restricted C d (opened C Q d j)) =
      ∑ i, ‖bellScale I‖^2 * ∑ l, ‖bellScale I‖^2 * ∑ w, ∑ u,
      mass (mask (fun y => ¬ sector C d y) *
        (Q j w (Matrix.single (C.F l) (C.E d u) 1) * ket ((0:Fin 2),C.D d i))) := by
  rw [mass_abs,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [mul_sum,ket_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [swap_sum]
  conv_rhs => rw [swap_sum]
  refine sum_congr rfl fun w _ => ?_
  conv_rhs => rw [swap_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type,swap_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun y _ => ?_
  simp only [Matrix.sub_apply,restricted,Matrix.of_apply,mask_eval,ket_eval,opened,raw]
  by_cases h : sector C d y <;> simp [h,mul_pow]

theorem outside_estimate [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) :
    ∑ j, mass (opened C Q d j - restricted C d (opened C Q d j)) ≤ 4 * N * ε := by
  simp only [leak_mass]
  rw [swap_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [← mul_sum]
  refine avg_sq (I := I) fun i => ?_
  rw [swap_sum]
  conv_lhs =>
    arg 2
    ext l
    rw [← mul_sum]
  refine avg_sq (I := I) fun l => le_trans ?_ (outside_probe hs hQ hpos C hA d i l)
  refine sum_le_sum fun j _ => sum_le_sum fun w _ => ?_
  have he : Function.Injective (C.E d) := by
    intro u v h
    exact ((flag_inj _ _ _ _ _).mp h).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image (C.E d)))
    (fun _ _ _ => mass_nonneg _))
  rw [sum_image he.injOn]

end QuantumSwitch.Accuracy.Allocation.Test
