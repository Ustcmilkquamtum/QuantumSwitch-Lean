import Accuracy.Allocation.Triple

/-! # Returning the two inverse square roots to the physical operators -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A : Type} [Fintype A] [DecidableEq A] {M N U V : CMatrix A}

omit [DecidableEq A] in
theorem sandwich_mono (hm : M ≤ N) (hu : Uᴴ = U) :
    U * M * U ≤ U * N * U := by
  simpa only [hu] using sand_mono hm U

omit [DecidableEq A] in
theorem sandwich_swap (h : Commute U V) (M : CMatrix A) :
    U * (V * M * V) * U = V * (U * M * U) * V := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U V,h.eq,Matrix.mul_assoc,h.symm.eq]

theorem sandwich_small (h : Commute U M) (hm : 0 ≤ M)
    (hu : U * U ≤ (2 : ℝ) • (1 : CMatrix A)) :
    U * M * U ≤ (2 : ℝ) • M := by
  rw [h.eq,Matrix.mul_assoc]
  simpa only [Matrix.mul_smul,Matrix.mul_one] using
    mul_mono_right hu hm (h.mul_left h) ((Commute.one_left M).smul_left (2 : ℝ))

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {m : ℕ}
  {i j : Fin m} {Z : CMatrix (Pair I)}

theorem component_triple (hz : ‖Z‖ ≤ 1/2) (c : Color) (h : i ≠ j) :
    component Z c c i * component Z c c j * component Z c c i ≤
      (2 / dim I)^2 • component Z c c i := by
  let U := undo Z i
  let V := undo Z j
  let P := cup I c c i
  let R := cup I c c j
  let B := component Z c c j
  have hc : Commute U V := word_comm h _ _
  have hp : Commute V P := word_cup h.symm _ _ _
  have hr : Commute U R := word_cup h _ _ _
  have hb : B = V * R * V := component_eq Z c c j
  have hd : Commute U B := by rw [hb]; exact (hc.mul_right hr).mul_right hc
  have hu : U * B * U ≤ (2 : ℝ) • B :=
    sandwich_small hd (component_nonneg _ _ _) (undo_square hz i)
  have hv : V * P * V ≤ (2 : ℝ) • P :=
    sandwich_small hp (cup_nonneg _ _) (undo_square hz j)
  have hm : P * B * P ≤ ((dim I)⁻¹^2 * 2) • P := by
    rw [hb,sandwich_swap hp.symm]
    refine (sandwich_mono (cup_triple h c) (undo_adjoint Z j)).trans ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_smul]
    exact smul_le_smul_of_nonneg_left hv (sq_nonneg _)
  have hw : P * (U * B * U) * P ≤ (2 / dim I)^2 • P := by
    refine (sandwich_mono hu (cup_adjoint c c i)).trans ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,show (2 / dim I)^2 = 2 * ((dim I)⁻¹^2 * 2) by
      rw [div_eq_mul_inv]; ring,mul_smul]
    exact smul_le_smul_of_nonneg_left hm (by norm_num)
  have hx := sandwich_mono hw (undo_adjoint Z i)
  rw [Matrix.mul_smul,Matrix.smul_mul] at hx
  rw [component_eq Z c c i]
  change (U * P * U) * B * (U * P * U) ≤ _ • (U * P * U)
  simpa only [U,Matrix.mul_assoc] using hx

theorem component_sq (hz : ‖Z‖ ≤ 1/2) (c : Color) (i : Fin m) :
    component Z c c i * component Z c c i ≤ (2 : ℝ) • component Z c c i := by
  have hm := sandwich_mono (undo_square hz i) (cup_adjoint (I := I) c c i)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,cup_mul] at hm
  have hh := sandwich_mono hm (undo_adjoint Z i)
  rw [Matrix.mul_smul,Matrix.smul_mul] at hh
  rw [component_eq]
  simpa only [Matrix.mul_assoc] using hh

end QuantumSwitch.Accuracy.Allocation
