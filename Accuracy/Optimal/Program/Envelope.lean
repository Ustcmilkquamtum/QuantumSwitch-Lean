import Accuracy.Optimal.Shared.ProgramRows

/-! # One exceptional set for both groups and every surviving compression -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k R : ℕ} [NeZero k] {τ η u : ℝ}
  {Z : CMatrix (Data k)} {D : Bit → CMatrix (Fin k)}

abbrev Rule (k : ℕ) := RowRule (Fin k) (Fintype.card (Fin k)+1)

def upper (R : ℕ) (τ u : ℝ) (D : Bit → CMatrix (Fin k)) (Z : CMatrix (Data k)) :=
  (∀ g : Bit, diagBlock Z g ≤ ((28/τ)*R) • (D g + u • (1 : CMatrix (Fin k)))) ∧
  ∀ Q : Bit → CMatrix (Fin k), (∀ g, IsStarProjection (Q g)) → (∀ g, D g * Q g = 0) →
    ‖blocks Q * Z * blocks Q‖ ≤ (28/τ)*u*R

theorem from_score (F : Rule k) (hz : 0 ≤ Z) (hd : ∀ g, 0 ≤ D g)
    (hc : ∀ g, (D g).trace.re ≤ k) (hr : k ≤ R) (ht : 0 < τ)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) (hu : 1 ≤ u)
    (h : scoreSum F R τ η Z D < Real.exp ((2+u)*R)) : upper R τ u D Z := by
  have h₀ : 0 ≤ u := zero_le_one.trans hu
  have hle (g : Bit) : diagBlock Z g ≤ (4*η*R/τ) • D g +
      (14*u*R/τ) • (1 : CMatrix (Fin k)) := by
    apply program_upper ht
    by_contra hn
    let B := τ • diagBlock Z g - (4*η*R) • D g
    have hB : B.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (smul_nonneg ht.le (diagBlock_nonneg hz g))).isHermitian.sub
        (Matrix.nonneg_iff_posSemidef.mp
          (smul_nonneg (show 0 ≤ 4*η*R by positivity) (hd g))).isHermitian
    have hc' : (D g).trace.re ≤ Fintype.card (Fin k) := by simpa using hc g
    have hw := F.dominates hB (program_trace (diagBlock_nonneg hz g) hc' ht.le ha hb R) hn
    simp only [B,realForm_smul,realForm_sub] at hw
    apply h.not_ge
    refine le_trans ?_ (hw.trans ?_)
    · rw [Real.exp_le_exp,Fintype.card_fin]
      have hm : (k:ℝ) ≤ R := by exact_mod_cast hr
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) R)]
    unfold scoreSum
    exact Finset.single_le_sum (f := fun i => ∑ j, F.weight j * Real.exp
      (τ * realForm (diagBlock Z i) (F.sample j) - 4*η*R*realForm (D i) (F.sample j)))
        (fun a _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (F.weight_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ g)
  constructor
  · intro g
    refine (hle g).trans ?_
    rw [smul_add,smul_smul]
    apply add_le_add
    · apply smul_le_smul_of_nonneg_right _ (hd _)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) ht.le
    apply smul_le_smul_of_nonneg_right _ zero_le_one
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith [mul_nonneg h₀ (Nat.cast_nonneg (α := ℝ) R)]
  intro Q hq he
  refine (compressed_norm hz hq (by positivity : 0 ≤ 14*u*R/τ)
    (fun g => survivor_upper (by positivity) (hq g) (he g) (hle g))).trans_eq ?_
  rw [show Fintype.card Bit = 2 by simp [Bit]]
  push_cast
  ring

end QuantumSwitch.Accuracy.Optimal.Program
