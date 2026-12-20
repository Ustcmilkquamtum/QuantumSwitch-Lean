import Accuracy.Erasure.Direct.Stage
import Accuracy.Cut.Effect
import Accuracy.Cut.Reference
import QuantumSwitch.Stinespring.JointTest

/-!
# A test with a common value for every common draw

Pull a fixed effect through the actual Borel integral. The hypothesis
bounds distance from the average and is never applied to a single draw.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open MeasureTheory Score
open scoped Matrix.Norms.L2Operator

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def test (F : CMatrix (I × X)) : CMatrix (X × I) →ₗ[ℂ] ℂ where
  toFun M := (F * M.submatrix (Equiv.prodComm I X) (Equiv.prodComm I X)).trace
  map_add' M N := by simp only [Matrix.submatrix_add, Pi.add_apply,
    Matrix.mul_add, Matrix.trace_add]
  map_smul' c M := by simp only [Matrix.submatrix_smul, Pi.smul_apply,
    Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

omit [DecidableEq I] [DecidableEq X] in
theorem test_trace (M : CMatrix (X × I)) :
    (M.submatrix (Equiv.prodComm I X) (Equiv.prodComm I X)).trace = M.trace :=
  Equiv.sum_comp (Equiv.prodComm I X) (fun z => M z z)

variable {T E : Register} {A : Channel T T}
  {μ : DilationLaw A E} {ε : ℝ}
  {Γ : Channel (T × T) ((T × E) × (T × E))}

theorem test_bound (hs : JointErrorAt μ (wait (T.tensor E) T) Γ ε)
    (P : Matrix (T × T) I ℂ) (hp : mass P = 1)
    {F : CMatrix (I × ((T × E) × (T × E)))} (hF : Good F) {b : ℂ}
    (hv : ∀ v : Dilation A E,
      (F * reference (commonUse v.iso (wait (T.tensor E) T)).map P).trace = b) :
    |(F * reference Γ.map P).trace.re - b.re| ≤ ε := by
  have ht : (vector P * (vector P)ᴴ).trace = 1 := by
    rw [vector_trace]
    exact Complex.ext hp
      (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose P).trace_nonneg).2.symm
  let ρ : State ((T × T) × I) := ⟨_, posSemidef_self_mul_conjTranspose _, ht⟩
  let M := wait (T.tensor E) T
  let W := (T × E) × (T × E)
  let B := (μ.average M ρ).matrix.submatrix (Equiv.prodComm I W) (Equiv.prodComm I W)
  have hb : (F * B).trace = b := by
    change (test F).toContinuousLinearMap (μ.average M ρ).matrix = b
    rw [μ.average_matrix, ← (test F).toContinuousLinearMap.integral_comp_comm
      (μ.idealOutput_integrable M ρ)]
    have hl (v : Dilation A E) :
        (test F).toContinuousLinearMap (DilationLaw.idealOutput M ρ v).matrix = b := hv v
    simp_rw [hl]
    simp
  rw [← hb]
  apply effect_error hF
  · rw [reference_tp, ← vector_trace, ht]
    exact ((test_trace _).trans (μ.average M ρ).trace_eq_one).symm
  · have hd := hs I ρ
    change (1/2 : ℝ) * traceNorm
      (extend I Γ.map ρ.matrix - (μ.average M ρ).matrix) ≤ ε at hd
    change traceNorm ((extend I Γ.map ρ.matrix - (μ.average M ρ).matrix).submatrix
      (Equiv.prodComm I W) (Equiv.prodComm I W)) ≤ _
    rw [traceNorm_submatrix_equiv]
    linarith

end QuantumSwitch.Accuracy.Erasure.Direct
