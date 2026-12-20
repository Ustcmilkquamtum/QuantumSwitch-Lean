import Accuracy.TwoSidedCorrection.ReceiverKraus

/-!
# Physical input of the two blocks of B calls

We generate n normalized Bell pairs with an untouched external system.
The first halves go to the n ordinary calls or the n auxiliary inputs of
the final parallel block. The other halves are retained.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Program Finset Wires
open scoped Kronecker

noncomputable section

variable {T X E : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] {n : ℕ}

def pairWeight (T : Type) [Fintype T] (n : ℕ) : ℂ := ((Real.sqrt (Fintype.card T) : ℂ)⁻¹) ^ n

omit [DecidableEq T] in
theorem pairWeight_normalized [Nonempty T] :
    (Fintype.card (Words n T) : ℂ) * (star (pairWeight T n) * pairWeight T n) = 1 := by
  have h : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  simp only [Words, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pairWeight, star_pow,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, ← pow_two, inv_pow]
  rw [← pow_mul, Nat.mul_comm, pow_mul, h, mul_inv_cancel₀]
  exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)

def pairInput (T X : Type) [Fintype T] [DecidableEq T] [DecidableEq X] (n : ℕ) :
    Matrix (Words n T × Words n T × X) X ℂ :=
  Matrix.of fun p x => if p.1 = p.2.1 ∧ p.2.2 = x then pairWeight T n else 0

theorem pairInput_iso [Nonempty T] : (pairInput T X n)ᴴ * pairInput T X n = 1 := by
  ext x y
  by_cases h : x = y <;>
    simp [pairInput, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite, sum_ite_irrel, h]
  · simpa using pairWeight_normalized (T := T) (n := n)
  · simp [Ne.symm h]

def pairs (T X : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype X] [DecidableEq X] (n : ℕ) :
    ReferenceIsometry X (Words n T × Words n T × X) :=
  ⟨pairInput T X n,pairInput_iso⟩

omit [Fintype X] in
theorem pairInput_apply (M : Matrix (Words n T) (Words n T) ℂ) (u v : Words n T) (x y : X) :
    (∑ w, M u w * pairInput T X n (w,v,x) y) =
      if x = y then M u v * pairWeight T n else 0 := by
  by_cases h : x = y <;> simp [pairInput, h, mul_ite]

omit [DecidableEq T] in
theorem lateVector_power (V : Matrix (T × E) T ℂ) (u : Words n (T × E)) (v : Words n T) :
    lateVector n V (u,v) = power n V u v * pairWeight T n := by
  simp [lateVector, copies, purified, power, Words.tensor_entry, pairWeight, prod_mul_distrib,
    mul_comm]

omit [DecidableEq T] in
theorem sample_power (V : Matrix (T × E) T ℂ) (e : Words n E) (u : Visible n T) :
    sample V e ((),u) = powerSlice V e (fun j => (u j).2.1) (fun j => (u j).1) * pairWeight T n := by
  simp [sample, earlyVector, productVector, choiVector, purified, powerSlice, Words.tensor_entry,
    pairWeight, prod_mul_distrib, joinWords_apply, mul_comm]

end

end QuantumSwitch.Accuracy.TwoSided.Routing
