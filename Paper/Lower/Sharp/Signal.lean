import Paper.Lower.Sharp.Test
import Paper.Lower.Estimate.Orders

/-!
# The actual mean measured signal

The statistic is independent of the Young inequality parameter and of the
window chosen to bound the interference. Both remain free after choosing
the physical experiment.
-/

namespace QuantumSwitch.Paper.Lower.Sharp

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Estimate
noncomputable section

def lower (ε η G : ℝ) (d r : ℕ) : ℝ :=
  (1-η)^2 * (1-2*((r : ℝ)/d)^2) - (1-(1-η)^2+2*ε) * gramCost G d r

def upper (η τ G C O : ℝ) (d r q j : ℕ) : ℝ :=
  70 * ((j:ℝ)/r + τ + rate d r q) * (gramCost G d r + defectCost O d r q) +
  2 * defectCost O d r q +
  (32 * τ⁻¹ * reverseCost η d q + 2 * rate d r q * O) +
  32 * (1+(q:ℝ)/r)^2 * (q:ℝ)^2 * tailCost C d j

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n j M N : ℕ} (L : Plan T R q n) (ι : T ↪ T × R) {ε η τ G C O : ℝ}

def measured (η : ℝ) (X : Pairs (T × R)) : ℝ :=
  avg η (fun s => L.signal s (cols ι X.1) (cols ι X.2))

def meanSignal (η : ℝ) : ℝ := ∫ X, measured L ι η X ∂law (T × R)

omit [DecidableEq R] [Nonempty R] in
theorem signal_continuous (s : Mask n) :
    Continuous (fun Z : Haar.Inputs T R => L.signal s Z.1 Z.2) := by
  unfold Plan.signal
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  refine continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.mul (Complex.continuous_conj.comp ?_) ?_
  · unfold v1 Haar.amplitude1
    refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c _ => Continuous.mul ?_ (Haar.bvalue_continuous _))
    exact (Complex.continuous_conj.comp (continuous_snd.matrix_elem _ _)).mul
      (Complex.continuous_conj.comp (continuous_fst.matrix_elem _ _))
  · unfold v0 Haar.amplitude0
    refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c _ => Continuous.mul ?_ (Haar.bvalue_continuous _))
    exact (Complex.continuous_conj.comp (continuous_fst.matrix_elem _ _)).mul
      (Complex.continuous_conj.comp (continuous_snd.matrix_elem _ _))

theorem measured_integrable (η : ℝ) :
    Integrable (measured L ι η) (law (T × R)) :=
  integrable_finsetSum Finset.univ fun s _ =>
    (Haar.columns_integrable ι (L.signal s) (signal_continuous L s)).const_mul (prob η s)

theorem signal_lower (c : SwitchCircuit T M N) (hc : L.Realizes c) (hs : c.Simulates ε)
    (h : Admissible ε η τ C (Fintype.card T) (Fintype.card R) q j)
    (HG : Gaussian.meanOrder ι ≤ gramCost G (Fintype.card T) (Fintype.card R)) :
    lower ε η G (Fintype.card T) (Fintype.card R) ≤ meanSignal L ι η := by
  have hu := (cross_integrable ι).const_mul ((1-η)^2)
  have hv := ((order_integrable ι).div_const 2).const_mul (1-(1-η)^2+2*ε)
  have hx := integral_mono (hu.sub hv) (measured_integrable L ι η)
    (fun X => L.signal_lower c hc hs h _ _ (Haar.cols_iso ι X.1) (Haar.cols_iso ι X.2))
  refine le_trans ?_ hx
  simp only [Pi.sub_apply]
  rw [integral_sub hu hv,integral_const_mul,integral_const_mul,integral_div,mean_order]
  have ha : 0 ≤ 1-(1-η)^2+2*ε := by
    nlinarith only [mul_nonneg h.noise_pos.le (sub_nonneg.mpr h.noise_le),h.noise_pos,h.epsilon]
  unfold lower
  have ht := mul_le_mul_of_nonneg_left (mean_cross ι h.rank) (sq_nonneg (1-η))
  linarith only [ht,mul_le_mul_of_nonneg_left HG ha]

end

end QuantumSwitch.Paper.Lower.Sharp
