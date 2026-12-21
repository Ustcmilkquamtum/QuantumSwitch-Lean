import Accuracy.Optimal.Moderate.Gaussian.Basic
import QuantumSwitch.Gaussian.Rotation

/-! # Simultaneous operator-norm and Hilbert–Schmidt estimates -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ}

theorem draw_law (j : Fin 3) :
    MeasurePreserving (fun x : Draw k => draw x j) (standard (Axis k)) (standard (Pair k)) :=
  (measurePreserving_eval (fun _ : Fin 3 => standard (Pair k)) j).comp
    (row_law (Fin 3) (Pair k))

theorem draw_continuous (j : Fin 3) : Continuous (fun x : Draw k => draw x j) :=
  continuous_pi fun m => continuous_apply (j,m)

theorem array_draw (j : Fin 3) : Continuous (fun x : Draw k => array (draw x j)) :=
  array_continuous.comp (draw_continuous _)

theorem core_closed (k : ℕ) : IsClosed (core k) := by
  unfold core
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (array_draw j).norm continuous_const

theorem core_inside {x : Draw k} (hx : x ∈ core k) : x ∈ inside k := by
  exact fun j => (hx j).trans (by linarith [Real.sqrt_nonneg k])

theorem single_tail (k : ℕ) :
    (standard (Pair k)).real {x | 16 * Real.sqrt k < ‖array x‖} ≤ Real.exp (-28*k) := by
  rw [show 16 * Real.sqrt k = 2*(8*Real.sqrt k) by ring]
  refine (op_tail (Fin k) (Fin k) (by positivity : 0 ≤ 8 * Real.sqrt k)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (show 9 ≤ Real.exp 9 by linarith [Real.add_one_le_exp 9]) _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Fintype.card_fin,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  congr 1
  ring

theorem core_tail (k : ℕ) :
    (standard (Axis k)).real (core k)ᶜ ≤ 3 * Real.exp (-28*k) := by
  let S := {x : Pair k → ℂ | 16 * Real.sqrt k < ‖array x‖}
  have hs : MeasurableSet S := measurableSet_lt measurable_const array_continuous.norm.measurable
  have hj (j : Fin 3) (_ : j ∈ Finset.univ) :
      (standard (Axis k)).real {x | draw x j ∈ S} ≤ Real.exp (-28*k) :=
    (pull (draw_law j) hs).le.trans (single_tail _)
  have hh : ∀ x : Draw k, (∀ j ∈ Finset.univ, draw x j ∉ S) → x ∉ (core k)ᶜ :=
    fun x h => not_not.mpr (fun j => le_of_not_gt (h j (Finset.mem_univ _)))
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    union_bound (fun j => {x | draw x j ∈ S}) hh hj

def large (k : ℕ) : Set (Draw k) :=
  {x | ∀ j, 3/4 * (k:ℝ)^2 ≤ lengthSq (draw x j)}

theorem length_continuous : Continuous (lengthSq (I:=Pair k)) := by unfold lengthSq; fun_prop

theorem large_closed (k : ℕ) : IsClosed (large k) := by
  unfold large
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const
    (length_continuous.comp (draw_continuous j))

theorem large_tail (k : ℕ) :
    (standard (Axis k)).real (large k)ᶜ ≤ 3 * Real.exp (-(k:ℝ)^2/50) := by
  let S := {x : Pair k → ℂ | lengthSq x ≤ 3/4 * (k:ℝ)^2}
  have hs : MeasurableSet S := measurableSet_le length_continuous.measurable measurable_const
  have hj (j : Fin 3) (_ : j ∈ Finset.univ) :
      (standard (Axis k)).real {x | draw x j ∈ S} ≤ Real.exp (-(k:ℝ)^2/50) := by
    rw [pull (draw_law j) hs]
    simpa only [Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq,S] using
      length_low (Pair k)
  have hh : ∀ x : Draw k, (∀ j ∈ Finset.univ, draw x j ∉ S) → x ∉ (large k)ᶜ :=
    fun x h => not_not.mpr (fun j => (lt_of_not_ge (h j (Finset.mem_univ _))).le)
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    union_bound (fun j => {x | draw x j ∈ S}) hh hj

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
