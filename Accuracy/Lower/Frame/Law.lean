import Accuracy.Lower.Frame.MeanDiagram

/-!
# Integration interface for a private metric

All conditions refer to a single distribution of private metrics.
The weight is left unnormalized. Both it and the score vanish outside
the permitted region. The integration identity is tested on a single
word, with neither the physical circuit nor its length fixed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure EqualMean (μ : Measure Ω) (f g : Ω → ℂ) : Prop where
  left : Integrable f μ
  right : Integrable g μ
  eq : (∫ x, f x ∂μ) = ∫ x, g x ∂μ

namespace EqualMean

variable {f g f' g' : Ω → ℂ}

theorem scale (a : ℂ) (h : EqualMean μ f g) :
    EqualMean μ (fun x => a * f x) (fun x => a * g x) := by
  refine ⟨h.left.const_mul a,h.right.const_mul a,?_⟩
  rw [integral_const_mul,integral_const_mul,h.eq]

theorem sum {I : Type} (s : Finset I) {u v : I → Ω → ℂ}
    (h : ∀ i ∈ s, EqualMean μ (u i) (v i)) :
    EqualMean μ (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, v i x) := by
  have hu := fun i hi => (h i hi).left
  have hv := fun i hi => (h i hi).right
  refine ⟨integrable_finsetSum _ hu,integrable_finsetSum _ hv,?_⟩
  rw [integral_finsetSum _ hu, integral_finsetSum _ hv]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

theorem sub (h : EqualMean μ f g) (h' : EqualMean μ f' g') :
    EqualMean μ (fun x => f x - f' x) (fun x => g x - g' x) := by
  refine ⟨h.left.sub h'.left,h.right.sub h'.right,?_⟩
  rw [integral_sub h.left h'.left, integral_sub h.right h'.right,h.eq,h'.eq]

theorem prod [SFinite μ] (h : EqualMean μ f g) (h' : EqualMean μ f' g') :
    EqualMean (μ.prod μ) (fun x => f x.1 * f' x.2) (fun x => g x.1 * g' x.2) := by
  refine ⟨h.left.mul_prod h'.left,h.right.mul_prod h'.right,?_⟩
  rw [integral_prod_mul,integral_prod_mul,h.eq,h'.eq]

theorem congr (h : EqualMean μ f g) (h₁ : ∀ x, f x = f' x) (h₂ : ∀ x, g x = g' x) :
    EqualMean μ f' g' := by
  rwa [← funext h₁, ← funext h₂]

end EqualMean

def scorePair (I : Finset (Pair k)) (S T : CMatrix (Pair k)) : CMatrix (Pair k) :=
  Matrix.of fun i j => ∑ p ∈ I, S i p * T j p

def baseline (k : ℕ) (I : Finset (Pair k)) : ℝ :=
  ((k : ℝ)⁻¹)^6 * I.card * ((k : ℝ)^2 - I.card)^2

theorem baseline_nonneg (k : ℕ) (I : Finset (Pair k)) : 0 ≤ baseline k I := by
  unfold baseline
  positivity

structure Law (k : ℕ) (μ : Measure Ω) (K : ℝ) where
  I : Finset (Pair k)
  symm : SymmetricMask I
  region : Set Ω
  Z : Ω → CMatrix (Pair k)
  P : Ω → CMatrix (Pair k)
  S : Ω → CMatrix (Pair k)
  w : Ω → ℝ
  w_nonneg : ∀ x, 0 ≤ w x
  w_integrable : Integrable w μ
  w_mass : 1 / 2 ≤ ∫ x, w x ∂μ
  w_off : ∀ x ∉ region, w x = 0
  S_off : ∀ x ∉ region, S x = 0
  realise : ∀ x ∈ region, ∃ G : Geometry k, G.Z = Z x
  norm : ∀ x ∈ region, Bound 1 (P x)
  horizontal : ∀ x ∈ region, Z x * P x = 0
  tr : ∀ x ∈ region, (P x).trace = (k : ℂ)^2 - I.card
  ibp : ∀ (a : Word k) (p : Pair k), p ∈ I → ∀ i : Pair k,
    EqualMean μ (fun x => (w x : ℂ) * a.direction (Z x) (P x) p i)
      (fun x => S x i p * a.value (Z x))
  cost : Ω × Ω → ℝ
  cost_positive : ∀ p, 0 < cost p
  cost_integrable : Integrable cost (μ.prod μ)
  cost_bound : ∀ p, Bound (cost p ^ 2) (reshuffle (scorePair I (S p.1) (S p.2)))
  cost_mean : (∫ p, cost p ∂μ.prod μ) ≤ K * k^5

end QuantumSwitch.Accuracy.Lower.Frame
