import Accuracy.Optimal.Precision.SectionChain
import Accuracy.Optimal.Precision.SectionPre

/-! # Both steering estimates with a common absolute constant -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


def SectionEstimate (A B : ℝ) (k₀ : ℕ) : Prop :=
  ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
  ∀ {P : Chain k q} {D : P.Split} {r : ℝ}, Chain.DataBounds D A r →
  ∀ (I : Finset (Fin q)) (J : Readout k P.Last) (c e : Bit), c ≠ e →
    (∀ V, J.subBlock I c e (P.run V) ≤ B*(k:ℝ)^3*load q k) ∧
    J.subWord I c e P.run ≤ B*(q:ℝ)^2

theorem section_estimate {A : ℝ} (ha : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ k₀, SectionEstimate A B k₀ := by
  obtain ⟨B,hB,b,hb⟩ := record_estimate A ha
  obtain ⟨W,hW,w,hw⟩ := prefix_estimate A ha
  refine ⟨max B W, lt_max_of_lt_left hB, max b w, ?_⟩
  intro k q _ hk hl P D r h I J c e hc
  have hh {P : Chain k q} {D : P.Split} (h : Chain.DataBounds D A r)
      (M : Readout k P.Last) :
      (∀ V, M.block c e (P.run V) ≤ B*(k:ℝ)^3*load q k) ∧
      M.word c e P.run ≤ W*(q:ℝ)^2 :=
    ⟨hb ((le_max_left _ _).trans hk) h.full P h.normalized h.controlled D
      (M.asChoice (P := P)) c e hc,
      hw ((le_max_right _ _).trans hk) hl r h.nn h.small P h.normalized h.controlled D
        h.localGood (M.asChoice (P := P)) c e hc⟩
  have ht : Chain.DataBounds (Parity.split I P D) A r :=
    ⟨ha,h.full,h.nn,h.small,h.normalized,Parity.controlled I P h.controlled,
      fun s => Parity.good I s (h.localGood s)⟩
  obtain ⟨h₁,h₂⟩ := hh h J
  obtain ⟨h₃,h₄⟩ := hh ht J
  constructor
  · intro V
    have h₅ := J.subBlock_le I hc (P.run V)
    specialize h₃ V
    erw [Parity.run] at h₃
    refine le_trans (b := B*(k:ℝ)^3*load q k) ?_ ?_
    · linarith only [h₅.trans (add_le_add (h₁ V) h₃)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (zero_le_one.trans h.full)
  refine le_trans (b := W*(q:ℝ)^2) ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sq_nonneg _))
  linarith only [(J.subWord_le I h hc).trans (add_le_add h₂ h₄)]

end QuantumSwitch.Accuracy.Optimal.Precision
