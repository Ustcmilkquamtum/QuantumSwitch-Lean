import Accuracy.TwoSidedCorrection.PortState
import Accuracy.TwoSidedCorrection.ExtendedSpectral
import Accuracy.TwoSidedCorrection.ScalarMean

/-!
# Probabilities and expectations of the port spectrum

The expression following (85) describes the law on every input. The value
assigned off the occupied sectors disappears from the expectation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Finset Auxiliary Tracial
open Young hiding spectral
open scoped Kronecker

noncomputable section

abbrev Edge := YoungDiagram × ℕ

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {d n : ℕ}
  {w z : YoungDiagram → ℝ}

def edges (d n : ℕ) (w : YoungDiagram → ℝ) := grid (occupied (n+1) w) d

def law (d n : ℕ) (w : YoungDiagram → ℝ) (f : Edge → ℝ) :=
  ∑ p ∈ edges d n w, probability d w p * f p

def functionOf (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w : YoungDiagram → ℝ)
    (f : Edge → ℝ) (r : ℝ) :=
  extended (edges (Fintype.card T) n w) (joint T n) f r

theorem Family.system (h : Family (Fintype.card T) (n+1) w) :
    OrthogonalSystem (edges (Fintype.card T) n w) (joint T n) :=
  jointSystem h

theorem Family.resolve (h : Family (Fintype.card T) (n+1) w) :
    ∑ p ∈ edges (Fintype.card T) n w, joint T n p =
      (1 : Matrix T T ℂ) ⊗ₖ supp T (n+1) w := by
  rw [amplify_supp]
  exact grid_sum h (fun _ hv => (mem_occupied.mp hv).1)

theorem Family.density (h : Family (Fintype.card T) (n+1) w) :
    (1 : Matrix T T ℂ) ⊗ₖ (state T (n+1) w * (state T (n+1) w)ᴴ) =
      functionOf T n w (fun p => coeff (Fintype.card T) w p.1 ^ 2) 0 := by
  rw [marginal, amplify, functionOf, extended_zero, spectral, spectral, edges, grid, sum_product]
  refine sum_congr rfl fun ν hv => ?_
  rw [← (h ν hv).resolution (mem_occupied.mp hv).1, Finset.smul_sum]
  simp only [joint, Complex.ofReal_pow]

theorem Family.function_commutes (h : Family (Fintype.card T) (n+1) w)
    (f : Edge → ℝ) (r : ℝ) :
    Commute ((1 : Matrix T T ℂ) ⊗ₖ (state T (n+1) w * (state T (n+1) w)ᴴ))
      (functionOf T n w f r) := by
  unfold Commute SemiconjBy
  rw [h.density, functionOf, functionOf, h.system.extended_mul, h.system.extended_mul]
  exact extended_congr (fun _ _ => mul_comm _ _) (mul_comm _ _)

omit [Nonempty T] in
theorem function_rotate (f : Edge → ℝ) (r : ℝ) (U : Matrix T T ℂ) (hu : Uᴴ * U = 1) :
    Commute (functionOf T n w f r) (U ⊗ₖ rotate U (n+1)) := by
  let V := U ⊗ₖ rotate U (n+1)
  have ha (p : Edge) : joint T n p * V = V * joint T n p :=
    (image_rotate U hu _ _).eq
  change functionOf T n w f r * V = V * functionOf T n w f r
  simp only [functionOf, extended, spectral, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.sum_mul, Matrix.mul_sum, ha]

omit [Nonempty T] in
theorem function_covariant (f : Edge → ℝ) (r : ℝ) :
    Covariant (state T (n+1) w * (state T (n+1) w)ᴴ) (block (functionOf T n w f r)) := by
  intro U hu
  exact ⟨rotate U (n+1), rotate_iso U hu, marginal_rotate U, function_rotate f r U hu⟩

theorem Family.trace_law (h : Family (Fintype.card T) (n+1) w) (f : Edge → ℝ) (r : ℝ) :
    (((1 : Matrix T T ℂ) ⊗ₖ (state T (n+1) w * (state T (n+1) w)ᴴ)) *
      functionOf T n w f r).trace / Fintype.card T = (law (Fintype.card T) n w f : ℂ) := by
  rw [h.density, functionOf, functionOf, h.system.extended_mul, zero_mul, extended_zero,
    spectral, Matrix.trace_sum, Finset.sum_div, law, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  rintro ⟨ν,i⟩ hi
  obtain ⟨hv,hi⟩ := mem_product.mp hi
  have hs := h ν hv
  have hn := (mem_occupied.mp hv).1
  rw [Matrix.trace_smul, smul_eq_mul, joint, rowImage,
    image_dimension (hs.shrink_size hn hi) (hs.shrink_height hi) hs.height (hs.branch hi),
    ← hs.weight_formula hi w]
  push_cast
  ring

theorem Family.mean (h : Family (Fintype.card T) (n+1) w) (f : Edge → ℝ) (r : ℝ) :
    meanBlocks (state T (n+1) w * (state T (n+1) w)ᴴ) (block (functionOf T n w f r)) =
      (law (Fintype.card T) n w f : ℂ) • (1 : Matrix T T ℂ) := by
  rw [scalar_mean (function_covariant f r), ← h.trace_law f r]
  rfl

theorem law_one (h : Family d (n+1) w) (hd : 0 < d) :
    law d n w (fun _ => 1) = mass (n+1) w := by
  rw [law, edges, grid, sum_product, mass]
  simp only [mul_one]
  exact sum_congr rfl fun ν hv => (h ν hv).total_weight hd w

theorem probability_nonneg {p : Edge} :
    0 ≤ probability d w p := by
  unfold probability ratioAt
  positivity

end

end QuantumSwitch.Accuracy.TwoSided.Ports
