import Accuracy.Optimal.Moments.Words
import QuantumSwitch.Gaussian.Wick

/-! # Wick contraction for a symmetric operator word -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Column
open Matrix QIT Lower Lower.Frame MeasureTheory Equiv
open scoped ComplexConjugate

variable {I X : Type} [Fintype X] [Fintype I] {n : ℕ}

def term (u : (Fin n → I) → X → ℂ) (f g : Fin n → I) (z : I → ℂ) :=
  ((∏ t, conj (z (f t))) * (∏ t, z (g t))) * overlap (u f) (u g)

theorem term_integrable (u : (Fin n → I) → X → ℂ) (f g : Fin n → I) :
    Integrable (term u f g) (Gaussian.standard I) :=
  (Gaussian.word_integrable f g).mul_const _

theorem mean_term [DecidableEq I] (u : (Fin n → I) → X → ℂ) (f g : Fin n → I) :
    (∫ z, term u f g z ∂Gaussian.standard I) =
      ∑ σ : Perm (Fin n), if f = g ∘ σ then overlap (u f) (u g) else 0 := by
  have h := Gaussian.wick f g
  simp only [Finset.prod_mul_distrib] at h
  unfold term
  rw [integral_mul_const,h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [ite_mul,one_mul,zero_mul,funext_iff,Function.comp_apply]

theorem mean_pairs [DecidableEq I] (u : (Fin n → I) → X → ℂ)
    (hu : ∀ f (σ : Perm (Fin n)), u (f ∘ σ) = u f) :
    (∫ z, ∑ f, ∑ g, term u f g z ∂Gaussian.standard I) =
      n.factorial * (∑ f, weight (u f) : ℝ) := by
  rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => term_integrable u f g]
  simp_rw [integral_finsetSum _ fun g _ => term_integrable u _ g,mean_term]
  rw [Finset.sum_comm]
  have h (g : Fin n → I) :
      (∑ f, ∑ σ : Perm (Fin n), if f = g ∘ σ then overlap (u f) (u g) else 0) =
      (n.factorial : ℂ) * weight (u g) := by
    rw [Finset.sum_comm]
    simp [hu,overlap_self,Fintype.card_perm]
  simp_rw [h]
  simp [← Finset.mul_sum]

variable [DecidableEq X] (A : I → CMatrix X)

theorem random_weight (v : X → ℂ) (z : I → ℂ) (n : ℕ) :
    (weight (random A z ^ n *ᵥ v) : ℂ) =
    ∑ f, ∑ g, term (fun f : Fin n → I => word A f *ᵥ v) f g z := by
  rw [← overlap_self,random_pow,Matrix.sum_mulVec,overlap_sum_left]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [overlap_sum_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Matrix.smul_mulVec,overlap_smul_left,overlap_smul_right,map_prod,term,mul_assoc]
  exact mul_left_comm _ _ _

theorem random_integrable (v : X → ℂ) (n : ℕ) :
    Integrable (fun z => weight (random A z ^ n *ᵥ v)) (Gaussian.standard I) := by
  have h := (integrable_finsetSum Finset.univ fun f _ =>
    integrable_finsetSum Finset.univ fun g _ =>
      term_integrable (fun f : Fin n → I => word A f *ᵥ v) f g).re
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  exact (congrArg Complex.re (random_weight A v z n)).symm

theorem wick (hc : ∀ i j, Commute (A i) (A j)) (v : X → ℂ) (n : ℕ) :
    (∫ z, weight (random A z ^ n *ᵥ v) ∂Gaussian.standard I) =
      n.factorial * mass A n v := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,mass_words A hc]
  simp_rw [random_weight]
  simpa using mean_pairs (fun f : Fin n → I => word A f *ᵥ v)
    (fun f σ => by rw [word_permute A hc])

end QuantumSwitch.Accuracy.Optimal.Moments.Column
