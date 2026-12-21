import Accuracy.Optimal.Outcome.Weights

/-! # An integrable reward under a subnormalized measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Outcome

open MeasureTheory
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048

variable {Ω : Type} {X : Register} {B : ℝ}

variable [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → CMatrix X} {p : Ω → ℝ}

theorem FiniteTest.integrable (h : FiniteTest A p B) (hA : ∀ z, 0 ≤ A z)
    (hi : Integrable A μ) (hn : ∀ z, 0 ≤ p z) (hm : AEStronglyMeasurable p μ) :
    Integrable p μ := by
  apply (hi.norm.mul_const B).mono' hm
  filter_upwards with z
  rw [Real.norm_of_nonneg (hn z)]
  exact h.single hA z

theorem FiniteTest.average (h : FiniteTest A p B) (hA : ∀ z, 0 ≤ A z)
    (hb : 0 ≤ B) (hi : Integrable A μ) (ht : (∫ z, A z ∂μ) ≤ 1)
    (hp : Integrable p μ) : (∫ z, p z ∂μ) ≤ B := by
  let S := {u : CMatrix X × ℝ | u.2 ≤ ‖u.1‖*B}
  have hc : IsClosed S := isClosed_le continuous_snd (continuous_fst.norm.mul continuous_const)
  have hs : (∫ z, (A z, p z) ∂μ) ∈ S := by
    refine integral_of_sums _ (hi.prodMk hp) hc ?_
    intro ι inst z w hw
    simp only [S,Set.mem_ofPred_eq,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,
      smul_eq_mul]
    exact h.bound hA ι z w hw
  rw [integral_pair hi hp] at hs
  have hp' : 0 ≤ ∫ z, A z ∂μ := integral_nonneg hA
  have hh := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp').mpr ht
  exact le_trans (show (∫ z, p z ∂μ) ≤ ‖∫ z, A z ∂μ‖*B from hs) (mul_le_of_le_one_left hb hh)

end QuantumSwitch.Accuracy.Optimal.Outcome
