import Accuracy.Lower.Frame.IbpEntry

/-!
# Summing the horizontal directions in the integration identity
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n}

def traces (P : CMatrix (Pair k)) (f : Pair k → Pair k → ℂ) :=
  (k : ℂ)⁻¹ * ∑ l, ∑ r, P r l * f l r

theorem traces_sub (P : CMatrix (Pair k)) (f g : Pair k → Pair k → ℂ) :
    traces P (fun l r => f l r - g l r) = traces P f - traces P g := by
  simp only [traces, mul_sub, Finset.sum_sub_distrib]

theorem traces_ket (P : CMatrix (Pair k)) (u : State C) (w : Pair k → Pair k → State C) :
    traces P (fun l r => overlap u (w l r)) =
      overlap u ((k : ℂ)⁻¹ • ∑ l, ∑ r, P r l • w l r) := by
  simp only [traces, overlap_smul_right, overlap_sum_right]

theorem traces_bra (P : CMatrix (Pair k)) (w : Pair k → Pair k → State C) (v : State C) :
    traces P (fun l r => overlap (w l.swap r.swap) v) =
      overlap ((k : ℂ)⁻¹ • ∑ l, ∑ r, turn P r l • w l r) v := by
  simp only [traces, overlap_smul_left, overlap_sum_left, turn, Matrix.of_apply,
    show conj (k : ℂ)⁻¹ = (k : ℂ)⁻¹ by simp, starRingEnd_apply, star_star]
  apply congrArg ((k : ℂ)⁻¹ * ·)
  conv => lhs; rw [sum_swap_all]
  apply Finset.sum_congr rfl
  intro l _
  conv => lhs; rw [sum_swap_all]
  rfl

theorem traces_returned (P : CMatrix (Pair k)) (u : State C) (w : Pair k → State C) :
    traces P (fun l r => overlap u (endOut C (unitEntry r) (w l))) =
      overlap u ((k : ℂ)⁻¹ • ∑ l, endOut C (part P l) (w l)) := by
  rw [traces_ket]
  simp only [endOut_part]

namespace Location

def defect (C : Protocol k n) (B A : Location k n) (b c d : Bit)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) : ℂ :=
  traces P (work C B A b c d I D)

theorem defect_eq (C : Protocol k n) (B A : Location k n) (b c d : Bit)
    {I : Finset (Pair k)} (hI : SymmetricMask I) (P D : CMatrix (Pair k)) :
    defect C B A b c d I P D =
      overlap (inFrame C b B.V c (trajectory C (B.family A) b c))
        (weighted C B A b d c d I P D) -
      overlap (weighted C B A b c d c I (turn P) (turn D))
        (inFrame C b B.V c (trajectory C (B.family A) b d)) -
      reply C B A b c d I P D := by
  unfold defect
  rw [show work C B A b c d I D = fun l r => _ from
    funext (fun l => funext (fun r => work_eq C B A b c d hI D l r))]
  rw [traces_sub, traces_sub, traces_ket, traces_returned]
  rw [traces_bra P (fun l r => L C B A d c I false (turn D) l (delta C B A b c d c r))]
  rw [reply, correlation_apply]
  rfl

private theorem zero_sum {J : Type} [Fintype J] [NeZero k]
    {f : J → Basis k → ℂ}
    (h : ∀ j, Integrable (f j) unitaryHaarMeasure ∧
      (∫ V, f j V ∂unitaryHaarMeasure) = 0) :
    Integrable (fun V => ∑ j, f j V) unitaryHaarMeasure ∧
      (∫ V, ∑ j, f j V ∂unitaryHaarMeasure) = 0 := by
  refine ⟨integrable_finsetSum _ (fun j _ => (h j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1)]
  exact Finset.sum_eq_zero fun j _ => (h j).2

private theorem zero_mul [NeZero k] {f : Basis k → ℂ}
    (a : ℂ) (h : Integrable f unitaryHaarMeasure ∧ (∫ V, f V ∂unitaryHaarMeasure) = 0) :
    Integrable (fun V => a * f V) unitaryHaarMeasure ∧
      (∫ V, a * f V ∂unitaryHaarMeasure) = 0 := by
  refine ⟨h.1.const_mul a, ?_⟩
  rw [integral_const_mul, h.2, mul_zero]

theorem defect_integral [NeZero k] (C : Protocol k n) (B A : Location k n) (b : Bit)
    {c d : Bit} (hcd : c ≠ d) (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    Integrable (fun V => defect C (B.frame V) A b c d I P D) unitaryHaarMeasure ∧
      (∫ V, defect C (B.frame V) A b c d I P D ∂unitaryHaarMeasure) = 0 :=
  zero_mul (k : ℂ)⁻¹ (zero_sum fun l => zero_sum fun r =>
    zero_mul (P r l) (work_integral C B A b hcd I D l r))

end Location
end QuantumSwitch.Accuracy.Lower.Frame
