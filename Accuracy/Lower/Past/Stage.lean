import Accuracy.Lower.Past.FreshHalf
import Accuracy.Lower.Past.Clip

/-!
# The list of earlier input tests and the small conditional trace
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n : ℕ} {s : Fin n}

def earlyAt (k : ℕ) (s i : Fin n) : Module.End ℂ (Head k s → ℂ) :=
  if hi : i ≤ s then early k ⟨i,hi⟩ else 0

def laterAt (k : ℕ) (s i : Fin n) : Module.End ℂ (Head k s → ℂ) :=
  if hi : i ≤ s then later k ⟨i,hi⟩ else 0

def stage (k : ℕ) (s : Fin n) (B : Finset (Fin n)) :
    (Head k s → ℂ) →ₗ[ℂ] (Fin n × Head k s → ℂ) where
  toFun u p := if p.1 ∈ B then laterAt k s p.1 u p.2 else 0
  map_add' u v := by funext p; by_cases h : p.1 ∈ B <;> simp [h]
  map_smul' z u := by funext p; by_cases h : p.1 ∈ B <;> simp [h]

theorem stage_weight (B : Finset (Fin n)) (u : Head k s → ℂ) :
    weight (stage k s B u) = ∑ i ∈ B, weight (laterAt k s i u) := by
  rw [weight,Fintype.sum_prod_type]
  have he (i : Fin n) : ∑ x, ‖stage k s B u (i,x)‖^2 =
      if i ∈ B then weight (laterAt k s i u) else 0 := by
    by_cases h : i ∈ B <;> simp [stage,h,weight]
  simp only [he,← Finset.sum_filter]
  simp

variable [NeZero k]

theorem stage_uniform (B : Finset (Fin n)) (hb : ∀ i ∈ B, i ≤ s) (u : Head k s → ℂ) :
    (k:ℝ)⁻¹ * (∑ a, ∑ b, weight (stage k s B (unitY s a b u))) =
      (B.card : ℝ) / (k:ℝ)^2 * weight u := by
  have he (a : Fin k) :
      (∑ b, weight (stage k s B (unitY s a b u))) =
      ∑ i ∈ B, ∑ b, weight (laterAt k s i (unitY s a b u)) := by
    simp only [stage_weight]
    rw [Finset.sum_comm]
  simp only [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  have hf (i : Fin n) (hi : i ∈ B) :
      (k:ℝ)⁻¹ * (∑ a, ∑ b, weight (laterAt k s i (unitY s a b u))) =
      (k:ℝ)⁻¹^2 * weight u := by
    simp only [laterAt,dite_eq_left (hb i hi)]
    exact fresh_later _ _
  rw [Finset.sum_congr rfl hf,Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_pow,div_eq_mul_inv]

theorem clip_uniform (B : Finset (Fin n)) (hb : ∀ i ∈ B, i ≤ s) (u : Head k s → ℂ) :
    (k:ℝ)⁻¹ * (∑ a, ∑ b, weight (clip (stage k s B) (unitY s a b u))) ≤
      (B.card : ℝ) / (k:ℝ)^2 * weight u := by
  rw [← stage_uniform B hb]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun b _ => clip_dominated _ _) (by positivity)

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
