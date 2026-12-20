import Accuracy.Allocation.Physical.RawMass
import Accuracy.Allocation.Physical.Return

/-! # The unweighted experiments use at most unit mass per selected slot -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {M N : ℕ}
  {H : History} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}

theorem mass_entries {A B : Type} [Fintype A] [Fintype B] (U : Matrix A B ℂ) :
    mass U = ∑ i, ∑ k, ‖U i k‖^2 := by rw [mass_abs,Fintype.sum_prod_type]

theorem norm_bell (I : Type) [Fintype I] : ‖bellScale I‖^2 = (Fintype.card I:ℝ)⁻¹ := by
  rw [bellScale,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt (by positivity)]

omit [DecidableEq I] in
theorem mass_inserted (C : Layout I T) (Q : SlotsMap I T H) (b e : Color) (j : H.J) :
    mass (inserted C Q b e j) = (Fintype.card I:ℝ)⁻¹ *
      ∑ i, mass (raw Q j (Matrix.single (C.D e i) C.s 1) b C.s) := by
  rw [mass_entries,Fintype.sum_prod_type]
  simp only [inserted,Matrix.of_apply,mass_entries,norm_mul,mul_pow,norm_bell,
    Finset.mul_sum]

omit [DecidableEq I] in
theorem mass_opened (C : Layout I T) (Q : SlotsMap I T H) (e : Color) (j : H.J) :
    mass (opened C Q e j) = (Fintype.card I:ℝ)⁻¹ *
      ∑ i, (Fintype.card I:ℝ)⁻¹ * ∑ l, ∑ u,
        mass (raw Q j (Matrix.single (C.F l) (C.E e u) 1) 0 (C.D e i)) := by
  rw [mass_entries,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (f : ((Fin 2 × T) × I) → ℝ) :
      ∑ z, f z = ∑ z : Fin 2 × T, ∑ l, f (z,l) := Fintype.sum_prod_type _
  simp only [he,opened,Matrix.of_apply,mass_entries,norm_mul,mul_pow,norm_bell,Finset.mul_sum]
  symm
  exact move3 _

variable [Nonempty I]

omit [DecidableEq I] in
theorem total_avg {V : Type} [Fintype V] (F : V → I → ℝ) {B : ℝ}
    (h : ∀ i, ∑ v, F v i ≤ B) :
    (∑ v, (Fintype.card I:ℝ)⁻¹ * ∑ i, F v i) ≤ B := by
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

omit [DecidableEq I] in
theorem opened_bound (hQ : Subrealizes c A Q) (C : Layout I T) (e : Color) :
    ∑ j, mass (opened C Q e j) ≤ N := by
  simp only [mass_opened]
  refine total_avg _ fun i => total_avg _ fun l => ?_
  exact flag_bound hQ C e 0 (C.D e i) (C.F l)

omit [DecidableEq I] in
theorem inserted_bound (hQ : Subrealizes c A Q) (C : Layout I T) (b e : Color) :
    ∑ j, mass (inserted C Q b e j) ≤ N := by
  simp only [mass_inserted]
  refine total_avg _ fun i => ?_
  exact raw_bound hQ b C.s (C.D e i) C.s

omit [Nonempty I] [DecidableEq I] in
theorem replacement_bound (hQ : Subrealizes c A Q) (C : Layout I T) (b : Color) :
    ∑ j, mass (replacement C Q b j) ≤ N := raw_bound hQ b C.s C.s C.s

end QuantumSwitch.Accuracy.Allocation.Physical
