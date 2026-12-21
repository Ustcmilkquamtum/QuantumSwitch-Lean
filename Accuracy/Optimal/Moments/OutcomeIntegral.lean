import Accuracy.Optimal.Moments.WordMeasurable

/-! # The output spaces may depend on the outcome -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 650000

variable {k q : ℕ} [NeZero k] {c e : Bit} {A r B : ℝ} {P : Chain k q}
  {Ω : Type} {Y : Ω → Register}

variable [MeasurableSpace Ω] {μ : Measure Ω} {v : Ω → Fin k → ℂ}
  {L : Layers} {a : L.Rows (Data k)} {ξ : Packed L k q P.Last}

theorem gram_weight {D E : Register} (K : Matrix D E ℂ) (Q : Type) [Fintype Q] [DecidableEq Q]
    (u : Q × E → ℂ) :
    weight (((1 : CMatrix Q) ⊗ₖ K) *ᵥ u) = energy ((1 : CMatrix Q) ⊗ₖ (Kᴴ*K)) u := by
  rw [← energy_one,energy_pull,Matrix.mul_one,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem Chain.reading_measurable (ht : Tracks a P.run ξ) (c e : Bit)
    (K : (z : Ω) → Matrix (Y z) P.Last ℂ)
    (hi : Integrable (fun z => (K z)ᴴ * K z) μ)
    (hv : ∀ i, AEStronglyMeasurable (fun z => v z i) μ)
    {U : CMatrix (Fin k)} (hu : Uᴴ * U = 1) :
    AEStronglyMeasurable (fun z => P.reading c e (K z) (v z) U) μ := by
  have hm (i j : P.Last) : AEStronglyMeasurable (fun z => ((K z)ᴴ*K z) i j) μ :=
    (show Continuous (fun A : CMatrix P.Last => A i j) from by fun_prop).comp_aestronglyMeasurable
      hi.aestronglyMeasurable
  have ht' (i : Fin k) : AEStronglyMeasurable (fun z : Ω × Basis k =>
      weight (((1 : CMatrix (Tape k q)) ⊗ₖ K z.1) *ᵥ P.word c e i (v z.1) z.2))
      (μ.prod unitaryHaarMeasure) := by
    simp_rw [gram_weight (Q := Tape k q),energy,overlap,
      Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply]
    apply Complex.continuous_re.comp_aestronglyMeasurable
    refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => ?_
    refine (Chain.word_measurable ht hv c e i s).star.mul ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun t _ => ?_
    exact (aestronglyMeasurable_const.mul (hm s.2 t.2).comp_fst).mul
      (Chain.word_measurable ht hv c e i t)
  simp_rw [P.reading_eq _ _ _ _ hu]
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ht' i).integral_prod_right'

end QuantumSwitch.Accuracy.Optimal.Moments
