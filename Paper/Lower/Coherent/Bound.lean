import Paper.Lower.Coherent.Diagonal

/-!
# Coherent overlap in terms of output mass, reverse tests, and discarded mass
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

theorem combine {x τ H W D B b ρ X Y : ℝ}
    (hx : 0 ≤ x) (hk : x ≤ 1/2) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hb : b ≤ B) (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hW : H ≤ 4*W + 2*B)
    (hX : X ≤ (2*x + x^2) * (H/2) + (D+1)*b)
    (hY : Y ≤ τ/2 * H + τ⁻¹/2 * ρ) :
    X + Y ≤ 8 * (x+τ) * W + 8 * τ⁻¹ * ρ + 8 * D * B := by
  have he : 2*x + x^2 + τ ≤ 4 * (x+τ) := by nlinarith only [hx,hk,hτ]
  have h₁ := mul_le_mul_of_nonneg_right he hH
  have h₂ := mul_le_mul_of_nonneg_left hW (show 0 ≤ x+τ by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hb (show 0 ≤ D+1 by linarith only [hD])
  have h₄ := mul_le_mul_of_nonneg_right (show 4*(x+τ) + (D+1) ≤ 8*D by
    linarith only [hD,hk,ht]) hB
  have h₅ : 0 ≤ τ⁻¹ * ρ := by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅,hX,hY]

namespace Lists

variable {N m n : ℕ} {E K R : Type} [Fintype E] [DecidableEq E] [Fintype K]
  [Fintype R] [DecidableEq R] [Nonempty R] (L : Lists N (m+1) (n+1)) (ι : R ↪ E) (d : E)

/-- A deterministic estimate at fixed isometries, independent of the number of
spectator wires or the probabilities with which the lists were selected. -/
theorem coherent {q k : ℕ} {τ B : ℝ}
    (hm : m ≤ q) (hn : n ≤ q) (hk : (k : ℝ) / Fintype.card R ≤ 1/2)
    (hτ : 0 < τ) (ht : τ ≤ 1)
    {h g : PairFamily N E K} (hu : L.Supported ι d h) (hv : L.Supported ι d g)
    (hh : L.discarded ι h k ≤ B) (hg : L.discarded ι g k ≤ B) :
    ‖overlap (L.collect ι d h) (L.collect ι d g)‖ ≤
      8 * ((k : ℝ) / Fintype.card R + τ) *
        (weight (L.collect ι d h) + weight (L.collect ι d g)) +
      8 * τ⁻¹ * L.penalty h g + 8 * (1 + (q : ℝ) / Fintype.card R)^2 * B := by
  have hd := L.different_bound ι d hm hn k hu hv
  have hs := L.diagonal h g hτ
  have h₁ := L.mass_bound ι d hk hu
  have h₂ := L.mass_bound ι d hk hv
  have hB : 0 ≤ B :=
    le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _) hh
  have hD : 1 ≤ (1 + (q : ℝ) / Fintype.card R)^2 := by
    nlinarith only [show 0 ≤ (q : ℝ) / Fintype.card R by positivity]
  refine (norm_le_norm_sub_add _ (L.same h g)).trans ?_
  exact combine (by positivity) hk hτ ht hD hB (by linarith only [hh,hg])
    (L.penalty_nonneg h g) (add_nonneg (L.total_nonneg h) (L.total_nonneg g))
    (by linarith only [h₁,h₂,hh,hg]) hd hs

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
