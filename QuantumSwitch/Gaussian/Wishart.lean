import QuantumSwitch.Gaussian.Assignments
import QuantumSwitch.Gaussian.TracePaths
import QuantumSwitch.Gaussian.Rotation

/-! # Wick expansion of square Wishart traces -/

open Equiv Matrix MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J A : Type} [DecidableEq I] [DecidableEq J] [Fintype A]

theorem weight_pair (a b : A → I) (c d : A → J) (σ : Perm A) :
    matchWeight (fun t => (a t,c t)) (fun t => (b t,d t)) σ =
      matchWeight a b σ * matchWeight c d σ := by
  rw [matchWeight,matchWeight,matchWeight,← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  by_cases ha : a t = b (σ t) <;> by_cases hc : c t = d (σ t) <;> simp [delta,ha,hc]

theorem weight_shift (a : A → I) (γ σ : Perm A) :
    matchWeight a (fun t => a (γ t)) σ = matchWeight a a (γ * σ) := rfl

theorem wick_term [Fintype I] [DecidableEq A] (a b : A → I) :
    (∫ x, ∏ t, conj (x (a t)) * x (b t) ∂standard I) = ∑ σ, matchWeight a b σ :=
  wick_delta a b

variable {K : Type} [Fintype K] [DecidableEq K] {p : ℕ}

theorem adjoint_word (hp : 0 < p) (B C : Fin p → Matrix K K ℂ) :
    (List.ofFn (fun t => (B t)ᴴ * C t)).prod.trace =
      ∑ b : Fin p → K, ∑ a : Fin p → K,
        ∏ t, conj (B t (a t) (b t)) * C t (a t) (b (finRotate p t)) := by
  rw [word_trace hp]
  refine sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,starRingEnd_apply]
  rw [Fintype.prod_sum]

def wishart (p : ℕ) (x : K × K → ℂ) := (((array x)ᴴ * array x)^p).trace

theorem wishart_expansion (hp : 0 < p) (x : K × K → ℂ) :
    wishart p x = ∑ b : Fin p → K, ∑ a : Fin p → K,
      ∏ t, conj (x (a t,b t)) * x (a t,b (finRotate p t)) := by
  simpa [wishart,array] using adjoint_word hp (fun _ => array x) (fun _ => array x)

omit [DecidableEq I] in
theorem word_integrable' [Fintype I] (a b : A → I) :
    Integrable (fun x => ∏ t, conj (x (a t)) * x (b t)) (standard I) := by
  simp_rw [prod_mul_distrib]
  exact word_integrable a b

theorem wishart_integrable (K : Type) [Fintype K] [DecidableEq K] (hp : 0 < p) :
    Integrable (wishart p) (standard (K × K)) := by
  rw [show wishart p (K := K) = _ from funext (wishart_expansion hp)]
  exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    word_integrable' (fun t => (a t,b t)) (fun t => (a t,b (finRotate p t)))

def loopWeight (k : ℕ) {p : ℕ} (σ : Perm (Fin p)) : ℂ :=
  (k:ℂ)^cycles σ * (k:ℂ)^cycles (finRotate p * σ)

theorem wishart_mean (K : Type) [Fintype K] [DecidableEq K] (hp : 0 < p) :
    (∫ x, wishart p x ∂standard (K × K)) =
      ∑ σ : Perm (Fin p), loopWeight (Fintype.card K) σ := by
  have hi (b a : Fin p → K) :=
    word_integrable' (fun t => (a t,b t)) (fun t => (a t,b (finRotate p t)))
  simp_rw [wishart_expansion hp]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hi b a))]
  simp_rw [integral_finsetSum _ (fun a _ => hi _ a),wick_term,weight_pair,weight_shift]
  simp_rw [show ∀ b : Fin p → K,
      (∑ a : Fin p → K, ∑ σ, matchWeight a a σ * matchWeight b b (finRotate p * σ)) =
        ∑ σ, ∑ a, matchWeight a a σ * matchWeight b b (finRotate p * σ) from fun _ => sum_comm]
  rw [sum_comm]
  simp_rw [← sum_mul,colors,← mul_sum,colors,loopWeight]

end QuantumSwitch.Gaussian
