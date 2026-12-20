import Accuracy.Lower.Encoded.Target
import Accuracy.Lower.Frame.Measurement
import Accuracy.Lower.Frame.Coercive
import QuantumSwitch.Circuits.Programmed.Mixed

/-!
# Squared-norm estimates for visible Kraus families
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X Y Z I J R : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype I] [Fintype J] [Fintype R] {a b : ℝ}

def Limited (a : ℝ) (K : I → Matrix Y X ℂ) : Prop :=
  ∀ u, ∑ i, weight (K i *ᵥ u) ≤ a * weight u

def effect (K : I → Matrix Y X ℂ) : CMatrix X := ∑ i, (K i)ᴴ * K i

theorem effect_pair (K : I → Matrix Y X ℂ) (u v : X → ℂ) :
    overlap u (effect K *ᵥ v) = ∑ i, overlap (K i *ᵥ u) (K i *ᵥ v) := by
  rw [effect,Matrix.sum_mulVec,overlap_sum_right]
  simp only [← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose]

theorem effect_mass (K : I → Matrix Y X ℂ) (u : X → ℂ) :
    (overlap u (effect K *ᵥ u)).re = ∑ i, weight (K i *ᵥ u) := by
  simp only [effect_pair,overlap_self,Complex.re_sum,Complex.ofReal_re]

omit [Fintype X] in
theorem effect_adjoint (K : I → Matrix Y X ℂ) : (effect K)ᴴ = effect K := by
  simp [effect,Matrix.conjTranspose_sum]

theorem effect_iso [DecidableEq X] {K : I → Matrix Y X ℂ} (h : effect K = 1) (u : X → ℂ) :
    ∑ i, weight (K i *ᵥ u) = weight u := by
  rw [← effect_mass,h,Matrix.one_mulVec,overlap_self,Complex.ofReal_re]

namespace Limited

variable {K : I → Matrix Y X ℂ} {L : J → Matrix Z Y ℂ}

theorem of_iso [DecidableEq X] (h : effect K = 1) : Limited 1 K :=
  fun u => by rw [effect_iso h,one_mul]

theorem mono (h : Limited a K) (ha : a ≤ b) : Limited b K :=
  fun u => (h u).trans (mul_le_mul_of_nonneg_right ha (weight_nonneg _))

theorem sequence (h : Limited a K) (g : Limited b L) (hb : 0 ≤ b) :
    Limited (b*a) (fun p : I × J => L p.2 * K p.1) := by
  intro u
  rw [Fintype.sum_prod_type,mul_assoc]
  simp only [← Matrix.mulVec_mulVec]
  have hh := mul_le_mul_of_nonneg_left (h u) hb
  rw [Finset.mul_sum] at hh
  exact (Finset.sum_le_sum fun _ _ => g _).trans hh

theorem pre {D : Matrix X Z ℂ} (h : Limited a K) (g : Bound b D) (ha : 0 ≤ a) :
    Limited (a*b) (fun i => K i * D) := by
  intro u
  simp only [← Matrix.mulVec_mulVec,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g _) ha)

theorem scale (h : Limited a K) (z : ℂ) :
    Limited (‖z‖^2 * a) (fun i => z • K i) := by
  intro u
  simp only [Matrix.smul_mulVec,weight_scale,← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u) (sq_nonneg _)

theorem extend [DecidableEq R] (h : Limited a K) :
    Limited a (fun i => K i ⊗ₖ (1 : CMatrix R)) := by
  intro u
  have he (i : I) (r : R) :
      (fun y => ((K i ⊗ₖ (1 : CMatrix R)) *ᵥ u) (y,r)) = K i *ᵥ fun x => u (x,r) := by
    funext y
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  simp only [weight_prod_right,he]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => h _

end Limited

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
