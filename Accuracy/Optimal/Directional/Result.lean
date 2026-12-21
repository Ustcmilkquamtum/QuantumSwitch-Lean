import Accuracy.Optimal.Directional.AllLoads
import Accuracy.Optimal.Directional.Observable

/-!
# Lemma S5.10, both directions and both tests

The prefixes include i = 0 and i = q. A single coefficient fixed by
the calibration works for every input, cut, measurement and choice of
the designated register. The output sum permits k arbitrary pairs of
unit directions, hence also an orthonormal output basis and a common
source vector. The reversed group pair gives the adjoint orientation.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory

variable {X Y E : Register} {c H : ℝ} [NeZero k] [NeZero K]

/-- Finite outcome version, with an arbitrary external Kraus family. -/
theorem directional_finite
    (G : Geometry k) (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hH : 1 ≤ H) (hO : CalibrationCode O c H) (hL : 1 ≤ load q k)
    (a : Tag K) (P : Deck (Device k K) X Y E q) (F : Frames k K)
    (r : P.live 0 → ℂ) (hr : weight r = 1) (U : Basis k) (i : Fin (q+1))
    {g d : Bit} (hgd : g ≠ d)
    {Ω : Type} [Fintype Ω] {V : Ω → Register}
    (J : (z : Ω) → Matrix (Fin k × V z)
      ((procedure (setup G O hc hc' hH hO hL) a P F r).X i) ℂ)
    (ht : (∑ z, (J z)ᴴ * J z) ≤ 1) :
    let f := prefixVector (setup G O hc hc' hH hO hL) a P F r U i
    let C₁ := constant K c H
    let L := load q k
    (∀ x v : Ω → Fin k → ℂ, (∀ z, weight (x z) = 1) → (∀ z, weight (v z) = 1) →
      (∑ z, bellRead f (J z) d (v z)) ≤ C₁ * (1+L/k) ∧
      (∑ z, signedRead f (J z) g d (x z) (v z)) ≤ C₁ * (1+L/k)) ∧
    (∀ x v : Fin k → Ω → Fin k → ℂ,
      (∀ b z, weight (x b z) = 1) → (∀ b z, weight (v b z) = 1) →
      (∑ z, ∑ b, signedRead f (J z) g d (x b z) (v b z)) ≤ C₁ * (k+L)) := by
  have h := setup_uniform G O hc hc' hH hO hL a P F r hr U i hgd
  exact ⟨h.finite J ht,h.finite_basis J ht⟩

/-- Joint positive and signed estimates for general measurable outcomes.
The result includes integrability of each measured quantity. -/
theorem directional
    (G : Geometry k) (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hH : 1 ≤ H) (hO : CalibrationCode O c H) (hL : 1 ≤ load q k)
    (a : Tag K) (P : Deck (Device k K) X Y E q) (F : Frames k K)
    (r : P.live 0 → ℂ) (hr : weight r = 1) (U : Basis k) (i : Fin (q+1))
    {g d : Bit} (hgd : g ≠ d)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → Register}
    (J : (z : Ω) → Matrix (Fin k × V z)
      ((procedure (setup G O hc hc' hH hO hL) a P F r).X i) ℂ)
    (hj : Observable μ J) (hi : Integrable (fun z => (J z)ᴴ * J z) μ)
    (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1) :
    let f := prefixVector (setup G O hc hc' hH hO hL) a P F r U i
    let C₁ := constant K c H
    let L := load q k
    (∀ x v : Ω → Fin k → ℂ, Coordinates μ x → Coordinates μ v →
      (∀ z, weight (x z) = 1) → (∀ z, weight (v z) = 1) →
      Integrable (fun z => bellRead f (J z) d (v z)) μ ∧
      (∫ z, bellRead f (J z) d (v z) ∂μ) ≤ C₁ * (1+L/k) ∧
      Integrable (fun z => signedRead f (J z) g d (x z) (v z)) μ ∧
      (∫ z, signedRead f (J z) g d (x z) (v z) ∂μ) ≤ C₁ * (1+L/k)) ∧
    (∀ x v : Fin k → Ω → Fin k → ℂ,
      (∀ b, Coordinates μ (x b)) → (∀ b, Coordinates μ (v b)) →
      (∀ b z, weight (x b z) = 1) → (∀ b z, weight (v b z) = 1) →
      Integrable (fun z => ∑ b, signedRead f (J z) g d (x b z) (v b z)) μ ∧
      (∫ z, ∑ b, signedRead f (J z) g d (x b z) (v b z) ∂μ) ≤ C₁ * (k+L)) := by
  have h := setup_uniform G O hc hc' hH hO hL a P F r hr U i hgd
  intro f C₁ L
  constructor
  · intro x v mx mv hx hv
    obtain ⟨bi,bh⟩ := h.bell J hi ht v hv (hj.bell f d mv)
    exact ⟨bi,bh,h.signed J hi ht x v hx hv (hj.signed f g d mx mv)⟩
  · intro x v mx mv hx hv
    exact h.basis J hi ht x v hx hv (fun b => hj.signed f g d (mx b) (mv b))

end QuantumSwitch.Accuracy.Optimal.Directional
