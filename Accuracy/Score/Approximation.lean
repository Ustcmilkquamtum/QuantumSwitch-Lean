import Accuracy.Score.Hypotheses
import Accuracy.Score.Parameters

/-! # From the three score hypotheses to a uniform approximation of the record -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score.Family.Hypotheses
open Matrix QIT Parameters
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {D : Family I} {A : D.J → Type}
  [∀ j, Fintype (A j)] {K L : CMatrix I} {w c ε p : ℝ} {n ℓ : ℕ} {V : D.Success A}
  (h : D.Hypotheses A K L w c ε p n V)
include h

theorem enlarge {c' : ℝ} (hc : c ≤ c') (he : 0 ≤ ε) :
    D.Hypotheses A K L w c' ε p n V where
  normalized := h.normalized
  count := h.count
  decoupled := h.decoupled.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  failure := h.failure.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc he))
  successful := h.successful.trans (mul_le_mul_of_nonneg_right hc he)

variable [Nonempty I]

theorem close (ht : Test p K L) (hw : w ≤ 1)
    (hp : 0 < p) (hq : p ≤ 1/4) (he : c * ε ≤ p) :
    |∑ j, (D.weights A K V j).trace.re - w| ≤ 6*p := by
  have hsum := code_trace_sum ht
  have he' := code_trace ht
  have hk : 1/2 ≤ (code K).trace.re := by linarith
  have hr := h.recovered (by linarith)
  have hs := h.weights_le hw hk
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mass_nonneg (overlap K (V j)))
  have hf := Finset.sum_nonneg (s := Finset.univ) (fun j _ => D.record_nonneg K L j)
  have h₁ := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mass_nonneg (V j - projection K (V j)))
  have h₂ := h.successful.trans he
  have h₃ := h.failure
  simp_rw [weights_mass] at hr hs ⊢
  have hb := mul_le_mul (show 1 - (code K).trace.re ≤ 2*p by linarith) hs hn
    (by positivity : 0 ≤ 2*p)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem approx (ht : Test p K L) (hw : w ≤ 1) (hc : 1 ≤ c)
    (hp : 0 < p) (hq : p ≤ 1/4) (he : c * ε ≤ p) (hn : n ≤ ℓ) :
    D.Approx K L p w (5*c*Real.sqrt ε) ℓ (D.weights A K V) := by
  have hk : 1/2 ≤ (code K).trace.re := by linarith [code_trace ht, code_trace_sum ht]
  have hc' : 0 ≤ c := by linarith
  refine ⟨weights_nonneg _ _, ?_, h.weights_le hw hk, h.close ht hw hp hq he,
    (h.count_le hk).trans ?_, (h.excess_le hw ht (by linarith)).trans ?_⟩
  · linarith [h.failure, (code_trace ht).2]
  · gcongr
  · have hsq : Real.sqrt (c*ε) ≤ c * Real.sqrt ε := by
      rw [Real.sqrt_mul hc']
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hc', by nlinarith⟩)
        (Real.sqrt_nonneg _)
    linarith

end QuantumSwitch.Accuracy.Score.Family.Hypotheses
