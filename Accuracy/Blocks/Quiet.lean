import Accuracy.Blocks.Decay

/-!
# Projecting all private decay records onto no jump

The amplitudes are Bell amplitudes. Their squared masses therefore
include the factor one half in the two basis-input probabilities.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {J : Type} [Fintype J] {W : J → Register} {m : J → ℕ}

abbrev Quiet (m : J → ℕ) := {j // decide (m j = 0)}
abbrev Columns (W : J → Register) (m : J → ℕ) :=
  Σ j : Quiet m, Words (m j) Q × (W j).basis

def rows (X : View Q Q W m) : Matrix Pair (Columns W m) ℂ :=
  Matrix.of fun p k => publicRows (X k.1) p k.2

theorem rows_gram (X : View Q Q W m) :
    rows X * (rows X)ᴴ = ∑ j : Quiet m, visible (X j) := by
  ext p r
  simp only [Matrix.sum_apply,visible,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_sigma,rows,Columns,Matrix.of_apply]

theorem rows_le (X : View Q Q W m) : rows X * (rows X)ᴴ ≤ view X := by
  rw [rows_gram,view]
  exact sub_le (fun j => decide (m j = 0)) _ (fun j => visible_nonneg (X j))

theorem rows_mass (X : View Q Q W m) :
    mass (rows X) = ∑ j : Quiet m, mass (X j) := by
  rw [mass,rows_gram,Matrix.trace_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (hidden_trace (X j)).symm

theorem rows_probability (X : View Q Q W m) {w b : ℝ}
    (hw : ∑ j, (hidden (X j)).trace.re = w)
    (hb : ∑ j, (m j : ℝ) * (hidden (X j)).trace.re ≤ b) :
    w - b ≤ mass (rows X) ∧ mass (rows X) ≤ w := by
  rw [rows_mass,← hw]
  refine ⟨?_,sub_le (fun j => decide (m j = 0)) (fun j => mass (X j)) (fun _ => mass_nonneg _)⟩
  rw [sub_le_iff_le_add,sub_sum (fun j => decide (m j = 0)) (fun j => mass (X j))]
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change mass (X j) ≤ _ + (m j : ℝ) * mass (X j)
  by_cases hm : m j = 0
  · simp [hm]
  · simp only [decide_eq_true_eq,ite_eq_right hm,zero_add]
    exact le_mul_of_one_le_left (mass_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hm)

def pop (X : View Q Q W m) (i : Q) :=
  mass (entry (i,0) * rows X) + mass (entry (i,1) * rows X)

theorem pop_eq (X : View Q Q W m) (i : Q) :
    pop X i = (partialTraceB (rows X * (rows X)ᴴ) i i).re := by
  have hr (t : Q) : mass (entry (i,t) * rows X) =
      ((rows X * (rows X)ᴴ) (i,t) (i,t)).re := by
    rw [mass,Matrix.trace,Fintype.sum_unique,Matrix.diag_apply,
      Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,entry_mul]
  rw [pop,hr,hr]
  simp only [partialTraceB,Q,Fin.sum_univ_two,Complex.add_re]

theorem pop_sum (X : View Q Q W m) : pop X 0 + pop X 1 = mass (rows X) := by
  simp [pop_eq,mass,Matrix.trace,partialTraceB,Q,Pair,Fintype.sum_prod_type,Fin.sum_univ_two]

end QuantumSwitch.Accuracy.Blocks
