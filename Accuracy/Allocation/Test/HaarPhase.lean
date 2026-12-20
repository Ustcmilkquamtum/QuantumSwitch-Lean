import Accuracy.Allocation.Overlap
import Accuracy.Allocation.Test.HaarPhaseData
import Accuracy.Allocation.Test.HaarPhaseFour

/-! # The two continuous phase tests and their common amplitude -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open Score Physical Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
    (C : Layout I T) (Q : SlotsMap I T H) {A : Channel T T} {p : ℝ} {Z : CMatrix (Pair I)}

theorem phase_cross (U : MatrixMap T T.controlled) :
    (fun z => cross C (U (phaseOp C z))) =
      interference (wave C 1 (U (direct C 0))) (wave C 1 (U (direct C 1)))
        (wave C 0 (U (direct C 0))) (wave C 0 (U (direct C 1))) := by
  funext z
  rw [cross,wave_phase C 1 U z,wave_phase C 0 U z]
  rfl

theorem continuous_cross (U : MatrixMap T T.controlled) :
    Continuous (fun z => cross C (U (phaseOp C z))) := by
  rw [phase_cross]
  exact continuous_interference _ _ _ _

theorem mode_cross (U : MatrixMap T T.controlled) :
    firstMode (fun z => cross C (U (phaseOp C z))) =
      (2:ℂ)⁻¹ • (wave C 1 (U (direct C 1)) * (wave C 0 (U (direct C 0)))ᴴ) := by
  rw [phase_cross,mode_interference]

theorem mode_physical :
    firstMode (fun z => physicalTerm C Q (phaseOp C z)) = (2:ℂ)⁻¹ • withDirect C Q := by
  unfold physicalTerm withDirect
  rw [mode_sum (fun j z => ∑ w, cross C (Q j w (phaseOp C z)))
    (fun j => continuous_finsetSum _ fun w _ => continuous_cross C (Q j w)),Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mode_sum (fun w z => cross C (Q j w (phaseOp C z))) (fun w => continuous_cross C (Q j w))]
  simp only [mode_cross,← Finset.smul_sum]
  ext
  simp [directVec,Matrix.sum_apply,Matrix.mul_apply,Finset.mul_sum]

theorem mode_ideal (p : ℝ) (Z : CMatrix (Pair I)) :
    firstMode (fun z => idealTerm C p Z (phaseOp C z)) = (2:ℂ)⁻¹ • withIdeal C p Z := by
  unfold idealTerm withIdeal
  rw [mode_sum (fun x z => cross C (switchOp (Physical.kraus C p Z x) (phaseOp C z)))
    (fun x => continuous_cross C (switchOpRight (Physical.kraus C p Z x))),Finset.smul_sum]
  exact sum_congr rfl fun x _ => mode_cross C (switchOpRight (Physical.kraus C p Z x))

theorem mode_matches_four (p : ℝ) (Z : CMatrix (Pair I)) :
    firstMode (fun z => physicalTerm C Q (phaseOp C z)) =
        (2:ℂ)⁻¹ • four (Pair I) (fun z => physicalTerm C Q (phaseOp C z)) ∧
      firstMode (fun z => idealTerm C p Z (phaseOp C z)) =
        (2:ℂ)⁻¹ • four (Pair I) (fun z => idealTerm C p Z (phaseOp C z)) := by
  rw [mode_physical,mode_ideal,four_physical,four_ideal]
  exact ⟨rfl,rfl⟩

/-- The first mode for the difference of the two ideal channels, including
the trace-preserving completions in the definition of the test. -/
theorem ideal_fourier (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z))
    (hp : 0 ≤ p) (hz : ‖Z‖ ≤ 1/2) :
    (∫ z : Circle, conj (z:ℂ) •
      (responseMap C (qSwitch A (Test.complete C.s (phaseOp C z)
        (phase_norm C z (Circle.norm_coe z)))).map -
       responseMap C (qSwitch A (Cut.certain C.s)).map) ∂circleLaw) =
      ((p:ℂ) / (2 * Fintype.card (Pair I))) • Zᵀ := by
  simp_rw [ideal_reset C hA,sub_zero,ideal_complete C hA]
  have he := mode_ideal C p Z
  rw [ideal_formula C hp (by rw [L_adjoint,L_square hz]),smul_smul,
    show (2:ℂ)⁻¹ * (p / (Fintype.card (Pair I):ℂ)) =
      (p:ℂ) / (2 * Fintype.card (Pair I)) by
      simp only [div_eq_mul_inv,_root_.mul_inv]; ring] at he
  exact he

end QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
