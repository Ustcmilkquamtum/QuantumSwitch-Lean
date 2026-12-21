import Accuracy.Optimal.Program.Exceptional

/-! # One choice of measurement and simultaneous control for all u ≥ 1 -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k R : ℕ} [NeZero k] {τ η u : ℝ} {J : Type} [Fintype J] {X : J → Register}
  {D : J → Bit → CMatrix (Fin k)}
  {f : (z : J) → CMatrix (Data k) → X z → ℂ} {p : J → Sample k → ℝ}

def Tilt (R : ℕ) (τ η : ℝ) (D : J → Bit → CMatrix (Fin k))
    (f : (z : J) → CMatrix (Data k) → X z → ℂ) :=
  ∀ (g : Bit) (w : Fin k → ℂ), lengthSq w = 1 →
    ∑ z, groupPenalty R η (D z g) w * response (f z) (groupShift g w τ) ≤
      Real.exp (2*η*R)

def Good (R : ℕ) (τ u : ℝ) (D : J → Bit → CMatrix (Fin k)) (p : J → Sample k → ℝ) :=
  ∃ E : J → Set (Sample k), (∀ z, MeasurableSet (E z)) ∧
    (∑ z, ∫ x in E z, p z x ∂standard (Data k × Data k)) ≤ 2*Real.exp (-u*R) ∧
    ∀ z, ∀ x ∉ E z, upper R τ u (D z) (collectiveK x)

theorem simultaneous (hp : ∀ z, Observation (f z) (p z)) (hd : ∀ z g, 0 ≤ D z g)
    (hc : ∀ z g, (D z g).trace.re ≤ k) (hr : k ≤ R)
    (ht : 0 < τ) (htb : τ ≤ 1/4) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (h : Tilt R τ η D f) (hu : 1 ≤ u) : Good R τ u D p := by
  obtain ⟨F⟩ := rowRule_exists (Fin k) (Fintype.card (Fin k)+1)
  let E := fun z => exceptional F R τ η u (D z)
  refine ⟨E,fun z => event_measurable _ _ _ _ _ _,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (Real.exp_pos ((2+u)*R))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z _ =>
      event_weight (hp z) F R ht.le htb η u (D z)).trans ?_
    exact (shiftedCost_sum F D (fun z => response (f z)) hr ht htb hb h).trans_eq
      (by rw [mul_left_comm,← Real.exp_add]; congr 2; ring)
  exact fun z x hx => from_score F (collectiveK_pos x) (hd z) (hc z) hr ht ha hb hu
    (lt_of_not_ge hx)

end QuantumSwitch.Accuracy.Optimal.Program
