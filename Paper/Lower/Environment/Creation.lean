import Paper.Lower.Environment.Domination

/-!
# Fermionic creation on the finite subset basis of the exterior algebra
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Use a fixed enumeration to orient the wedge monomials. -/
def parity (i : R) (S : Finset R) : ℂ :=
  (-1) ^ (S.filter fun j => Fintype.equivFin R j < Fintype.equivFin R i).card

omit [DecidableEq R] in
@[simp] theorem parity_norm (i : R) (S : Finset R) : ‖parity i S‖ = 1 := by
  simp [parity]

theorem parity_insert {i j : R} {S : Finset R} (hj : j ∉ S) :
    parity i (insert j S) =
      if Fintype.equivFin R j < Fintype.equivFin R i then -parity i S else parity i S := by
  unfold parity
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_neg_one]
  · rfl

/-- Left exterior multiplication by basis vector i, on all degrees at once. -/
def creation (R : Type) [Fintype R] [DecidableEq R] (i : R) : CMatrix (Finset R) :=
  of fun S U => if i ∈ U then 0 else if S = insert i U then parity i U else 0

@[simp] theorem creation_entry (i : R) (S U : Finset R) :
    creation R i S U = if i ∈ U then 0 else if S = insert i U then parity i U else 0 := rfl

theorem creation_gram (i : R) :
    (creation R i)ᴴ * creation R i = diagonal (fun S => if i ∈ S then 0 else (1 : ℂ)) := by
  ext S U
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hS : i ∈ S
  · by_cases h : S = U
    · subst U; simp [hS]
    · simp [hS,h]
  by_cases hU : i ∈ U
  · have h : S ≠ U := by rintro rfl; contradiction
    simp [h,hU]
  have hi : insert i S = insert i U ↔ S = U := by
    constructor
    · intro h
      simpa [hS,hU] using congrArg (fun A => Finset.erase A i) h
    · exact fun h => congrArg (insert i) h
  by_cases h : S = U
  · subst U
    have hs : conj (parity i S) * parity i S = 1 := by
      rw [Complex.conj_mul', parity_norm]; simp
    simp [hS,hs]
  · have hk : insert i S ≠ insert i U := mt hi.mp h
    simp [hS,hU,h,hk.symm]

theorem creation_norm (R : Type) [Fintype R] [DecidableEq R] (i : R) :
    ‖creation R i‖ ≤ 1 := by
  have h : ‖creation R i‖ * ‖creation R i‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, creation_gram, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun S => by split <;> simp
  nlinarith

end

end QuantumSwitch.Paper.Lower.Environment
