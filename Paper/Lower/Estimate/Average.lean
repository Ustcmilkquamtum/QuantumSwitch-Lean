import Paper.Lower.Estimate.Pointwise

/-!
# Averaging the reverse estimate over replacement masks
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {η : ℝ}

def avg (η : ℝ) (f : Mask n → ℝ) : ℝ :=
  ∑ s, prob η s * f s

theorem avg_const (η : ℝ) (n : ℕ) (a : ℝ) : avg η (fun _ : Mask n => a) = a := by
  rw [avg,← Finset.sum_mul,prob_sum,one_mul]

theorem avg_add (η : ℝ) (f g : Mask n → ℝ) :
    avg η (fun s => f s + g s) = avg η f + avg η g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_mul (η a : ℝ) (f : Mask n → ℝ) :
    avg η (fun s => a * f s) = a * avg η f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem avg_mono (h₀ : 0 ≤ η) (h₁ : η ≤ 1) {f g : Mask n → ℝ}
    (h : ∀ s, f s ≤ g s) : avg η f ≤ avg η g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (prob_nonneg h₀ h₁ s)

variable {T : Register} [Nonempty T] {R : Type} [Fintype R]
  {q j : ℕ} (L : Plan T R q n) (W V : StiefelArray T R)

namespace Plan

theorem avg_reversal (hq : q ≤ Fintype.card T ^ 2)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) (h₀ : 0 < η) (h₁ : η ≤ 1) :
    avg η (fun s => L.reversal s W V) ≤ 2 * reverseCost η (Fintype.card T) q := by
  have h (l : Fin 2) := both_average L.c L.A L.B (probe T) l L.ρ W V
    L.disjoint L.a L.b hq (probe_weight T) hw hv h₀ h₁
  simp only [reversal]
  rw [avg_add,two_mul]
  exact add_le_add (h 0).1 (h 1).2

def residual (η : ℝ) (W V : StiefelArray T R) : ℝ := avg η (fun s => L.defect s W V)

variable [Nonempty R] [DecidableEq R] {ε τ a Ctail : ℝ}

theorem avg_signal
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (h : Admissible ε η τ Ctail (Fintype.card T) (Fintype.card R) q j)
    (hwa : TailBound (block W) q j a) (hva : TailBound (block V) q j a) :
    avg η (fun s => L.signal s W V) ≤
      35 * ((j : ℝ) / Fintype.card R + τ) * (orderMass W V + L.residual η W V) +
      τ⁻¹ * L.residual η W V + 32 * τ⁻¹ * reverseCost η (Fintype.card T) q +
      32 * (1 + (q : ℝ) / Fintype.card R)^2 * (q : ℝ)^2 * a := by
  have he := avg_mono h.noise_pos.le h.noise_le
    (fun s => L.pointwise W V s hw hv h.ratio h.tau_pos h.tau_le hwa hva)
  rw [avg_add,avg_add,avg_add,avg_mul,avg_add,avg_const,avg_mul,avg_mul,avg_mul,avg_const] at he
  refine he.trans ?_
  have hr := mul_le_mul_of_nonneg_left (L.avg_reversal W V h.budget hw hv
    h.noise_pos h.noise_le) (show 0 ≤ τ⁻¹ from (inv_pos.mpr h.tau_pos).le)
  unfold residual
  linarith only [hr]

end Plan

end

end QuantumSwitch.Paper.Lower.Estimate
