import Accuracy.Optimal.Moments.WireOps
import Accuracy.Optimal.Moments.Bracket

/-! # Spectator costs of contractions and two-index changes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H}

namespace Product

theorem wire_bound (X : Register) {B : CMatrix (Fin k)} (hb : ‖B‖ ≤ b) :
    Product A 0 b (wire H X B) := by
  have h := (Bound.of_norm B).mono (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  exact single _ ((norm_nonneg _).trans hb) h.tensor_right

theorem two_bound (X : Register) {B D : CMatrix (Fin k)} (hb : ‖B‖ ≤ b) (hd : ‖D‖ ≤ c) :
    Product A 0 (b*c) (twoWires H X B D) := by
  have h₁ := (Bound.of_norm B).mono (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  have h₂ := (Bound.of_norm D).mono (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  have h := (h₂.tensor_right (Z := X)).tensor_left.comp
    (h₁.tensor_right (Z := Fin k × X)) (sq_nonneg b)
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,← mul_pow] at h
  exact single _ (mul_nonneg ((norm_nonneg _).trans hb) ((norm_nonneg _).trans hd)) h

theorem switch_bound (k : ℕ) (X : Register) :
    Product A 0 1 (switchIndex (k := k) H X) := by
  have h : Bound ((1:ℝ)^2) (1 : CMatrix (twice k X)) := by intro v; simp
  exact single _ zero_le_one (h.permute (Equiv.refl _) (swapIndex X))

theorem sum {I : Type} (s : Finset I) {T : I → Op H Y X} {w : I → ℝ}
    (ht : ∀ i ∈ s, Product A p (w i) (T i)) :
    Product A p (∑ i ∈ s, w i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Product.zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ht _ (Finset.mem_insert_self _ _)).plus (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)))

theorem groups {T : Bit → Bit → Op H Y X}
    (h : ∀ i j, Product A p b (T i j)) :
    Product A p (4*b) (∑ i, ∑ j, T i j) := by
  have hh := sum (w := fun _ : Bit => ∑ _ : Bit, b) Finset.univ
    (fun i _ => sum (w := fun _ : Bit => b) Finset.univ (fun j _ => h i j))
  rw [show (4:ℝ)*b = ∑ _ : Bit, ∑ _ : Bit, b by simp [Bit]; ring]
  exact hh

end Product

end QuantumSwitch.Accuracy.Optimal.Moments
