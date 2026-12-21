import Accuracy.Optimal.Directional.Uniform
import Accuracy.Optimal.Moments.Outside
import Accuracy.Optimal.Outcome.Kraus

/-!
# Outcome-dependent designated registers

A Kraus map can both process all external memory and identify a register
D of dimension k in its output. The remaining output may have a different
dimension for each outcome. The tape is never an input of this map.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory

variable {X Y : Register}

/-- Apply one Kraus map and move its first output D next to the tape. -/
def branch (J : Matrix (Fin k × Y) X ℂ) (f : Tape k n × X → ℂ) :
    (Tape k n × Fin k) × Y → ℂ :=
  (((1 : CMatrix (Tape k n)) ⊗ₖ J).submatrix (Equiv.prodAssoc _ _ _) id) *ᵥ f

/-- Real quadratic form of a test acting on the tape and D. -/
def bill (M : CMatrix (Tape k n × Fin k)) (J : Matrix (Fin k × Y) X ℂ)
    (f : Tape k n × X → ℂ) :=
  energy (M ⊗ₖ (1 : CMatrix Y)) (branch J f)

theorem bill_nonneg {M : CMatrix (Tape k n × Fin k)} (h : 0 ≤ M)
    (J : Matrix (Fin k × Y) X ℂ) (f : Tape k n × X → ℂ) :
    0 ≤ bill M J f :=
  (Complex.nonneg_iff.mp ((h.posSemidef.kronecker Matrix.PosSemidef.one).dotProduct_mulVec_nonneg
    (branch J f))).1

theorem bill_gram (M : CMatrix (Tape k n × Fin k)) (J : Matrix (Fin k × Y) X ℂ)
    (f : Tape k n × X → ℂ) :
    bill (Mᴴ * M) J f =
      weight ((M ⊗ₖ (1 : CMatrix Y)) *ᵥ branch J f) := by
  rw [← energy_gram,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem bill_tape (P : CMatrix (Tape k n)) (J : Matrix (Fin k × Y) X ℂ)
    (f : Tape k n × X → ℂ) :
    bill (P ⊗ₖ (1 : CMatrix (Fin k))) J f = energy (P ⊗ₖ (Jᴴ * J)) f := by
  let e := Equiv.prodAssoc (Tape k n) (Fin k) Y
  have he : (P ⊗ₖ (1 : CMatrix (Fin k))) ⊗ₖ (1 : CMatrix Y) =
      (P ⊗ₖ (1 : CMatrix (Fin k × Y))).submatrix e e := by
    ext ⟨⟨r,i⟩,a⟩ ⟨⟨s,j⟩,b⟩
    by_cases h : i = j <;> simp [e,Matrix.one_apply,Matrix.kroneckerMap_apply,h]
  rw [bill,branch,energy_pull,he,← sandwich_reindex e,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_one]

theorem bill_le {M : CMatrix (Tape k n × Fin k)} {P : CMatrix (Tape k n)}
    (h : M ≤ P ⊗ₖ (1 : CMatrix (Fin k))) (J : Matrix (Fin k × Y) X ℂ)
    (f : Tape k n × X → ℂ) :
    bill M J f ≤ energy (P ⊗ₖ (Jᴴ * J)) f :=
  (energy_mono (kron_mono_left Matrix.PosSemidef.one h) _).trans_eq (bill_tape P J f)

theorem weighted {I : Type} [Fintype I] {Y : I → Register}
    {P : CMatrix (Tape k n)} (hp : 0 ≤ P) (f : Tape k n × X → ℂ)
    (M : I → CMatrix (Tape k n × Fin k)) (h : ∀ i, M i ≤ P ⊗ₖ (1 : CMatrix (Fin k)))
    (J : (i : I) → Matrix (Fin k × Y i) X ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : (∑ i, w i • ((J i)ᴴ * J i)) ≤ 1) :
    (∑ i, w i * bill (M i) (J i) f) ≤ Signed.price (Double.density f) P := by
  rw [Signed.price,Double.density_test]
  refine le_trans ?_ (energy_mono (kron_mono hp.posSemidef ht) f)
  rw [Signed.kronecker_sum,energy_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.kronecker_smul,energy_scalar]
  exact mul_le_mul_of_nonneg_left (bill_le (h i) (J i) f) (hw i)

theorem average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Register}
    {P : CMatrix (Tape k n)} (hp : 0 ≤ P) (f : Tape k n × X → ℂ)
    (M : Ω → CMatrix (Tape k n × Fin k)) (hn : ∀ i, 0 ≤ M i)
    (h : ∀ i, M i ≤ P ⊗ₖ (1 : CMatrix (Fin k)))
    (J : (i : Ω) → Matrix (Fin k × Y i) X ℂ)
    (hi : Integrable (fun z => (J z)ᴴ * J z) μ) (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1)
    (hm : AEStronglyMeasurable (fun z => bill (M z) (J z) f) μ) :
    Integrable (fun z => bill (M z) (J z) f) μ ∧
    (∫ z, bill (M z) (J z) f ∂μ) ≤ Signed.price (Double.density f) P := by
  have hb : 0 ≤ Signed.price (Double.density f) P := by
    rw [Signed.price,Double.density_test]
    exact (Complex.nonneg_iff.mp ((hp.posSemidef.kronecker
      Matrix.PosSemidef.one).dotProduct_mulVec_nonneg f)).1
  refine Outcome.integrate_measurable (Y := fun i => Register.of (Fin k × Y i)) J _
    hb hi ht (fun z => bill_nonneg (hn z) (J z) f) hm ?_
  intro I _ z w hw hw'
  exact weighted (Y := fun i => Y (z i)) hp f (fun i => M (z i)) (fun i => h (z i))
    (fun i => J (z i)) w hw hw'

end QuantumSwitch.Accuracy.Optimal.Directional
