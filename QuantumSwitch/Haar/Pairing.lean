import QuantumSwitch.Haar.Operator

/-! # Haar pairings of continuous functions -/

open QIT MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  {f g r : Frame E → ℂ} {ι : Type}

def pairing (f g : Frame E → ℂ) : ℂ :=
  ∫ V, conj (f V) * g V ∂unitaryHaarMeasure

theorem pairing_swap (f g : Frame E → ℂ) :
    conj (pairing f g) = pairing g f := by
  rw [pairing,pairing,← integral_conj]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

theorem pairing_add (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    pairing f (fun V => g V + r V) = pairing f g + pairing f r := by
  unfold pairing
  simp only [mul_add]
  exact integral_add (integrable (hf.star.mul hg)) (integrable (hf.star.mul hr))

theorem pairing_sub (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    pairing f (fun V => g V - r V) = pairing f g - pairing f r := by
  unfold pairing
  simp only [mul_sub]
  exact integral_sub (integrable (hf.star.mul hg)) (integrable (hf.star.mul hr))

theorem pairing_mul (f g : Frame E → ℂ) (c : ℂ) :
    pairing f (fun V => c * g V) = c * pairing f g := by
  rw [pairing,pairing,← integral_const_mul]
  simp only [mul_left_comm]

theorem pairing_sum (hf : Continuous f) {F : ι → Frame E → ℂ}
    (s : Finset ι) (hg : ∀ i ∈ s, Continuous (F i)) :
    pairing f (fun V => ∑ i ∈ s, F i V) = ∑ i ∈ s, pairing f (F i) := by
  unfold pairing
  simp only [mul_sum]
  exact integral_finsetSum s (fun i hi => integrable (hf.star.mul (hg i hi)))

theorem pairing_sum_left {F : ι → Frame E → ℂ}
    (s : Finset ι) (hf : ∀ i ∈ s, Continuous (F i)) (hg : Continuous g) :
    pairing (fun V => ∑ i ∈ s, F i V) g = ∑ i ∈ s, pairing (F i) g := by
  rw [← pairing_swap,pairing_sum hg s hf,map_sum]
  simp only [pairing_swap]

theorem pairing_factor (f g r : Frame E → ℂ) :
    pairing f (fun V => conj (r V) * g V) = pairing (fun V => r V * f V) g := by
  simp only [pairing,map_mul,mul_left_comm,mul_comm]

theorem pairing_sq (f : Frame E → ℂ) :
    pairing f f = ((∫ V, ‖f V‖^2 ∂unitaryHaarMeasure : ℝ) : ℂ) := by
  rw [pairing,← integral_complex_ofReal]
  simp [Complex.conj_mul']

theorem pairing_D (i j : E) (hf : Regular f) (hg : Regular g) :
    pairing f (D i j g) = pairing (D j i f) g := D_adjoint i j hf hg

end QuantumSwitch.Haar
