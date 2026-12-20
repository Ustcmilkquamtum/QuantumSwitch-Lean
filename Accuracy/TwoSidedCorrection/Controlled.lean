import Accuracy.TwoSidedCorrection.OperatorNorm
import QuantumSwitch.Channels.Switch

/-!
# Rectangular controlled isometries

The bound on the full input is the bound on the changed block. No
assumption about the control being diagonal is made.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def gate (P Q : Matrix β α ℂ) : Matrix (Fin 2 × β) (Fin 2 × α) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then
    (if x.1 = 0 then P x.2 y.2 else Q x.2 y.2) else 0

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem gate_adj (P Q : Matrix β α ℂ) : (gate P Q)ᴴ = gate Pᴴ Qᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simp [gate, apply_ite (starRingEnd ℂ)]
  simp [gate,h,Ne.symm h]

omit [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem gate_mul (A B : Matrix γ β ℂ) (P Q : Matrix β α ℂ) :
    gate A B * gate P Q = gate (A * P) (B * Q) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> by_cases hi : i = 0 <;>
    simp [gate, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
      sum_ite_irrel, h, hi] <;> grind

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem gate_same (P : Matrix β α ℂ) :
    gate P P = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [gate,Matrix.one_apply,ite_mul]

omit [Fintype α] [DecidableEq β] in
theorem gate_iso {P Q : Matrix β α ℂ} (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) :
    (gate P Q)ᴴ * gate P Q = 1 := by
  rw [gate_adj, gate_mul, hp, hq, gate_same, Matrix.one_kronecker_one]

omit [DecidableEq α] in
theorem gate_switch (A B : Matrix α α ℂ) :
    gate (B*A) (A*B) = switchOp A B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [gate, switchOp_apply]

def injectOne (α : Type) [DecidableEq α] : Matrix (Fin 2 × α) α ℂ :=
  Matrix.of fun x y => if x.1 = 1 then (1 : Matrix α α ℂ) x.2 y else 0

theorem injectOne_iso : (injectOne α)ᴴ * injectOne α = 1 := by
  ext x y
  simp [injectOne, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    apply_ite (starRingEnd ℂ), mul_ite, sum_ite_irrel, eq_comm]

theorem gate_diff (P Q R : Matrix β α ℂ) :
    gate P Q - gate P R = injectOne β * (Q - R) * (injectOne α)ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [gate, injectOne, Matrix.mul_apply, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite]

theorem gate_distance (P Q R : Matrix β α ℂ) :
    ‖gate P Q - gate P R‖ ≤ ‖Q-R‖ := by
  rw [gate_diff]
  refine (right_contraction ?_ _).trans
    (left_contraction (opNorm_le_one_of_isometry injectOne_iso) _)
  rw [l2_opNorm_conjTranspose]
  exact opNorm_le_one_of_isometry injectOne_iso

end

end QuantumSwitch.Accuracy.TwoSided.Routing
