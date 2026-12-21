import Accuracy.Optimal.Moments.Arbitrary

/-! # Joint measurability of the record derivative on the outcome and frame spaces -/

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

omit [NeZero k] in
theorem totalMark_measurable (hv : ∀ i, AEStronglyMeasurable (fun z => v z i) μ)
    (q : ℕ) (X : Register) (c e : Bit) (x i j : Fin k) (s t : Tape k q × X) :
    AEStronglyMeasurable (fun z => totalMark q X c e x (v z) i j s t) μ := by
  simp only [totalMark,Matrix.kroneckerMap_apply,collectiveOp,Matrix.sum_apply,atSite_entry]
  apply AEStronglyMeasurable.mul _ aestronglyMeasurable_const
  refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
  apply AEStronglyMeasurable.mul _ aestronglyMeasurable_const
  simp only [mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.aestronglyMeasurable_fun_sum _ fun y _ =>
    (hv y).star.mul aestronglyMeasurable_const

theorem Chain.word_measurable (ht : Tracks a P.run ξ)
    (hv : ∀ i, AEStronglyMeasurable (fun z => v z i) μ)
    (c e : Bit) (x : Fin k) (s : P.State) :
    AEStronglyMeasurable (fun z : Ω × Basis k => P.word c e x (v z.1) z.2 s)
      (μ.prod unitaryHaarMeasure) := by
  simp only [word,Finset.sum_apply,Matrix.mulVec,dotProduct]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun t _ => ?_
  have hh := ((ht.deriv (c,i) (e,j)).regular t).continuous
  exact (totalMark_measurable hv q P.Last c e x i j s t).comp_fst.mul
    (hh.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable

end QuantumSwitch.Accuracy.Optimal.Moments
