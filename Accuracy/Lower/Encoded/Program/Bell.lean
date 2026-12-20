import Accuracy.Lower.Encoded.Program.Family
import QuantumSwitch.Young.Bell.Output

/-!
# One list of Bell contractions and its Schur row estimate
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young QuantumSwitch.Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {m : ℕ}

abbrev Leftovers (T : Type) (m : ℕ) := Σ s : Fin m, Rest T s

def contraction (T : Type) [Fintype T] [DecidableEq T] (m : ℕ) :
    Matrix (Leftovers T m) (T × Words m T) ℂ :=
  Matrix.of fun i x => (J T i.1)ᴴ i.2 x

omit [Nonempty T] in
theorem contraction_gram :
    (contraction T m)ᴴ * contraction T m = Γ T m := by
  ext x y
  simp only [Γ,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_sigma,contraction,Matrix.of_apply,
    Matrix.conjTranspose_apply,star_star]

theorem contraction_bound :
    Bound (m : ℝ) (contraction T m) := by
  intro v
  have he (s : Fin m) : Bound 1 (J T s) := by
    intro x
    have hi := gram_energy (J T s) x
    rw [J_isometry,Matrix.one_mulVec,overlap_self] at hi
    rw [one_mul]
    exact (Complex.ofReal_injective hi).symm.le
  trans ∑ s : Fin m, weight ((J T s)ᴴ *ᵥ v)
  · rw [weight,Fintype.sum_sigma]
    exact le_rfl
  · refine (Finset.sum_le_sum fun s _ => (he s).adjoint zero_le_one v).trans_eq ?_
    simp

omit [Nonempty T] in
theorem gram_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {M : Matrix Y X ℂ} {a : ℝ} (h : ‖Mᴴ * M‖ ≤ a) : Bound a M := by
  intro u
  have h₀ : 0 ≤ a := (norm_nonneg _).trans h
  have he := (overlap_sq u ((Mᴴ * M) *ᵥ u)).trans
    (mul_le_mul_of_nonneg_left (Bound.of_norm (Mᴴ * M) u) (weight_nonneg _))
  rw [gram_energy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)] at he
  refine le_of_sq_le_sq (he.trans ?_) (mul_nonneg h₀ (weight_nonneg _))
  rw [mul_pow,mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (sq_nonneg _)

theorem contraction_cut (j : ℕ) (hj : 0 < j) :
    Bound (1 + (j:ℝ)/(Fintype.card T : ℝ))
      (contraction T m * ((1 : CMatrix T) ⊗ₖ rowCut T m j)) := by
  apply gram_bound
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    rowCut_adjoint,← Matrix.mul_assoc,Matrix.mul_assoc _ (contraction T m)ᴴ,
    contraction_gram]
  refine (row_bound T m j hj).trans ?_
  exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
    (by positivity)) _

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
