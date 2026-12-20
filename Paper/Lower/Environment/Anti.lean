import Paper.Lower.Environment.Creation

/-!
# Anticommutation of exterior creation operators
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]

theorem creation_mul (i j : R) (S U : Finset R) :
    (creation R i * creation R j) S U =
      if j ∈ U then 0 else creation R i S (insert j U) * parity j U := by
  rw [Matrix.mul_apply]
  by_cases h : j ∈ U <;> simp [h]

theorem creation_anti (i j : R) :
    creation R i * creation R j = -(creation R j * creation R i) := by
  ext S U
  rw [Matrix.neg_apply, creation_mul, creation_mul]
  by_cases h : i = j
  · subst j; simp
  by_cases hi : i ∈ U
  · simp [hi]
  by_cases hj : j ∈ U
  · simp [hj]
  have hd := (Fintype.equivFin R).injective.ne h
  by_cases hS : S = insert i (insert j U)
  · rcases lt_or_gt_of_ne hd with hlt | hlt <;>
      simp [hi,hj,h,Ne.symm h,Finset.insert_comm j i,hS,parity_insert hi,parity_insert hj,
        hlt,not_lt_of_ge hlt.le,mul_comm]
  · simp [hi,hj,hS, Finset.insert_comm j i]

end

end QuantumSwitch.Paper.Lower.Environment
