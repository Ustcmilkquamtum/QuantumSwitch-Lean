import QuantumSwitch.Stinespring.Haar
import QuantumSwitch.Channels.Append

/-!
# The first moment of a Haar-random column

We sample a unit vector as a fixed column of a Haar unitary. The mean
of each rank-one matrix is the maximally mixed state. The proof uses
right invariance to average over all columns and unitarity to sum them.
-/

namespace QuantumSwitch.Visibility

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

abbrev UGroup (E : Type) [Fintype E] [DecidableEq E] := Matrix.unitaryGroup E ℂ

def column (a : E) (U : UGroup E) : PureVector E where
  amp i := U.val i a
  trace_rankOne_eq_one := by
    have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      ite_eq_left rfl, mul_comm] using!
      congrFun (congrFun h a) a

theorem column_entry (a : E) (U : UGroup E) (i j : E) :
    (column a U).state.matrix i j = U.val i a * star (U.val j a) := rfl

theorem column_continuous (a : E) :
    Continuous (fun U : UGroup E => (column a U).state.matrix) := by
  apply continuous_matrix
  intro i j
  simp_rw [column_entry]
  exact (continuous_subtype_val.matrix_elem i a).mul (continuous_subtype_val.matrix_elem j a).star

theorem sum_columns (U : UGroup E) (i j : E) :
    (∑ a, (column a U).state.matrix i j) = (1 : CMatrix E) i j := by
  have h : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, column_entry] using
    congrFun (congrFun h i) j

def exchangeColumns (a b : E) : UGroup E :=
  ⟨(ReferenceIsometry.ofEquiv (Equiv.swap a b)).matrix,
    Matrix.mem_unitaryGroup_iff'.mpr (ReferenceIsometry.ofEquiv (Equiv.swap a b)).isometry⟩

theorem exchange_entry (a b : E) (U : UGroup E) (i : E) :
    (U * exchangeColumns a b).val i a = U.val i b := by
  change (U.val * (ReferenceIsometry.ofEquiv (Equiv.swap a b)).matrix) i a = _
  rw [Matrix.mul_apply]
  simp [ReferenceIsometry.ofEquiv_matrix_apply, mul_ite]

variable [Nonempty E]

theorem equal_columns (a b i j : E) :
    (∫ U, (column a U).state.matrix i j ∂unitaryHaarMeasure) =
      ∫ U, (column b U).state.matrix i j ∂unitaryHaarMeasure := by
  have h := integral_map
    (μ := unitaryHaarMeasure)
    (continuous_id.mul (continuous_const (y := exchangeColumns a b))).measurable.aemeasurable
    (((column_continuous a).matrix_elem i j).aestronglyMeasurable)
  change (∫ U, (column a U).state.matrix i j
    ∂Measure.map (· * exchangeColumns a b) unitaryHaarMeasure) =
      (∫ U, (column a (U * exchangeColumns a b)).state.matrix i j ∂unitaryHaarMeasure) at h
  rw [DilationLaw.haar_right] at h
  simpa only [column_entry, exchange_entry] using h

theorem first_moment (a i j : E) :
    (∫ U, (column a U).state.matrix i j ∂unitaryHaarMeasure) =
      (Fintype.card E : ℂ)⁻¹ * (1 : CMatrix E) i j := by
  have hd : (Fintype.card E : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ b ∈ Finset.univ, Integrable (fun U => (column b U).state.matrix i j)
      unitaryHaarMeasure := fun b _ =>
    ((column_continuous b).matrix_elem i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm := integral_finsetSum Finset.univ h
  simp_rw [sum_columns, fun b => equal_columns b a i j] at hm
  rw [integral_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
  simp only [probReal_univ, one_smul] at hm
  rw [hm, inv_mul_cancel_left₀ hd]

end

end QuantumSwitch.Visibility
