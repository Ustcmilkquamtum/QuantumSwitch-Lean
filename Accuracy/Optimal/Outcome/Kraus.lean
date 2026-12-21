import Accuracy.Optimal.Outcome.Average

/-! # Subnormalized Kraus measurements with an arbitrary outcome space -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Outcome

open MeasureTheory
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {Ω : Type} {X : Register} {B : ℝ}

open Lower Lower.Frame

variable {U V D : Register}

def scaled (K : Matrix V U ℂ) (w : ℝ) := (Real.sqrt w : ℂ) • K

theorem scaled_square (K : Matrix V U ℂ) {w : ℝ} (hw : 0 ≤ w) :
    (scaled K w)ᴴ * scaled K w = w • (Kᴴ * K) := by
  rw [scaled,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt hw,Complex.coe_smul]

theorem scaled_total {ι : Type} [Fintype ι] {Y : ι → Register}
    (K : (i : ι) → Matrix (Y i) U ℂ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, (scaled (K i) (w i))ᴴ * scaled (K i) (w i) = ∑ i, w i • ((K i)ᴴ * K i) :=
  Finset.sum_congr rfl fun i _ => scaled_square _ (hw i)

theorem scaled_weight (K : Matrix V U ℂ) (v : D × U → ℂ) {w : ℝ} (hw : 0 ≤ w) :
    weight (((1 : CMatrix D) ⊗ₖ scaled K w) *ᵥ v) =
      w * weight (((1 : CMatrix D) ⊗ₖ K) *ᵥ v) := by
  rw [scaled,Matrix.kronecker_smul,Matrix.smul_mulVec,weight_scale,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hw]

variable [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Register}

theorem integrate (K : (z : Ω) → Matrix (Y z) X ℂ) (p : Ω → ℝ)
    (hb : 0 ≤ B) (hi : Integrable (fun z => (K z)ᴴ * K z) μ)
    (ht : (∫ z, (K z)ᴴ * K z ∂μ) ≤ 1)
    (hp : ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (w : ι → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i • ((K (z i))ᴴ * K (z i))) ≤ 1 → ∑ i, w i * p (z i) ≤ B) :
    (∫ z, p z ∂μ) ≤ B := by
  by_cases h : Integrable p μ
  · exact FiniteTest.average (A := fun z => (K z)ᴴ * K z) (p := p) (μ := μ) (B := B) hp
      (fun z => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg) hb hi ht h
  rw [integral_undef h]
  exact hb

theorem integrate_measurable (K : (z : Ω) → Matrix (Y z) X ℂ) (p : Ω → ℝ)
    (hb : 0 ≤ B) (hi : Integrable (fun z => (K z)ᴴ * K z) μ)
    (ht : (∫ z, (K z)ᴴ * K z ∂μ) ≤ 1)
    (hn : ∀ z, 0 ≤ p z) (hm : AEStronglyMeasurable p μ)
    (hp : ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (w : ι → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i • ((K (z i))ᴴ * K (z i))) ≤ 1 → ∑ i, w i * p (z i) ≤ B) :
    Integrable p μ ∧ (∫ z, p z ∂μ) ≤ B := by
  have hs : FiniteTest (fun z => (K z)ᴴ * K z) p B := hp
  have hK (z : Ω) : 0 ≤ (K z)ᴴ * K z :=
    (Matrix.posSemidef_conjTranspose_mul_self (K z)).nonneg
  have h := hs.integrable hK hi hn hm
  exact ⟨h,hs.average hK hb hi ht h⟩

end QuantumSwitch.Accuracy.Optimal.Outcome
