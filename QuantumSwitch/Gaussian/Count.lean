import QuantumSwitch.Gaussian.RoundTrace
import QuantumSwitch.Gaussian.LoopBounds

/-!
# Exact dimension factors in the centered Wick expansion

Only the two endpoint inputs can be summed separately. The shared internal
coordinates contribute a third permutation through the relative order.
-/

open Finset Equiv MeasureTheory
noncomputable section
namespace QuantumSwitch.Gaussian

theorem split_sum {A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]
    (f : (A → I × J) → ℂ) :
    (∑ z, f z) = ∑ x : A → I, ∑ y : A → J, f (fun t => (x t,y t)) := by
  rw [← (Equiv.arrowProdEquivProdArrow A (fun _ => I) (fun _ => J)).symm.sum_comp f,
    Fintype.sum_prod_type]
  rfl

variable {K R : Type} [DecidableEq K] [DecidableEq R] {p : ℕ}

theorem coupling_eq (a b c d : Fin p → K) (i j : Fin p → R) (σ τ : Perm (Fin p)) :
    coupling (fun t => (i t,j t)) (fun t => (a t,b t,c t,d t)) σ τ =
      matchWeight i i (finRotate p * σ) * (matchWeight j j (finRotate p * τ) *
      (matchWeight a a σ * (matchWeight b b τ *
      (matchWeight c d σ * matchWeight c d τ)))) := by
  simp only [coupling,xi,xo,yi,yo,weight_pair,weight_shift]
  ring

def internalCount {p : ℕ} (σ τ : Perm (Fin p)) := cycles σ + cycles τ + cycles (σ⁻¹*τ)

def externalCount {p : ℕ} (σ τ : Perm (Fin p)) :=
  cycles (finRotate p * σ) + cycles (finRotate p * τ)

def dimensionFactor (k r : ℕ) {p : ℕ} (σ τ : Perm (Fin p)) : ℝ :=
  (r:ℝ)^externalCount σ τ * (k:ℝ)^internalCount σ τ

theorem coupling_sum (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    (σ τ : Perm (Fin p)) :
    (∑ s : Lab R p, ∑ q : Internal K p, coupling s q σ τ) =
      (dimensionFactor (Fintype.card K) (Fintype.card R) σ τ : ℂ) := by
  simp only [split_sum,coupling_eq]
  simp_rw [← Finset.mul_sum,intermediate_colors,← Finset.sum_mul,colors]
  simp only [dimensionFactor,internalCount,externalCount,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,pow_add]
  ring

open Classical in
theorem centered_moment (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    (hp : 0 < p) :
    (∫ z, (centeredTrace p z).re ∂doubles ((K × R) × K)) =
      ∑ σ : Perm (Fin p), ∑ τ, if survives σ τ then
        dimensionFactor (Fintype.card K) (Fintype.card R) σ τ else 0 := by
  have h : (∫ z, (centeredTrace p z).re ∂doubles ((K × R) × K)) =
      (∫ z, centeredTrace p z ∂doubles ((K × R) × K)).re := integral_re (trace_integrable K R hp)
  rw [h,centered_expansion K R hp]
  simp only [Complex.re_sum,coupling_sum,apply_ite Complex.re,Complex.ofReal_re,Complex.zero_re]

end QuantumSwitch.Gaussian
