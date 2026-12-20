import Accuracy.Lower.Frame.FreshX
import Accuracy.Lower.Frame.FreshY

/-!
# The last insertion estimate

The two independent comparison effects are positive tests on one
private leg and the spectator. The outer inverse metric costs at most
four in squared norm. On the level of squared norms the last insertion
costs 4/k³ times the two tests, or 4/k times the middle test if the
endpoint is only known to be contractive.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped Kronecker

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]

omit [DecidableEq S] in
theorem raw_fresh [NeZero k] (V : Basis k) (d : Bit)
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound (k : ℝ)⁻¹ (side B))
    (w : Block k R × Target k → ℂ) :
    weight (seen (rawQuery V d) (closeRaw B) *ᵥ w) ≤
      ((k : ℝ)⁻¹)^3 * (weight (seen (rawQuery V d) (core false (byBlock B)) *ᵥ w) +
        weight (seen (rawQuery V d) (core true (bellTest k R)) *ᵥ w)) := by
  rw [fresh_score, fresh_score V d (core false _), fresh_score V d (core true _)]
  rw [fresh_X]
  have hx : 0 ≤ ∑ j, weight (core true (bellTest k R) *ᵥ seedX d w j) :=
    Finset.sum_nonneg fun _ _ => weight_nonneg _
  have hy : 0 ≤ ∑ j, weight (core false (byBlock B) *ᵥ seedY d w j) :=
    Finset.sum_nonneg fun _ _ => weight_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (fresh_Y hb d w) (by positivity : 0 ≤ (k : ℝ)⁻¹)
  have h₂ := mul_nonneg (by positivity : 0 ≤ ((k : ℝ)⁻¹)^4) (add_nonneg hx hy)
  linarith only [h₁,h₂]

omit [DecidableEq S] in
theorem raw_general (V : Basis k) (d : Bit) {a : ℝ}
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound a B)
    (w : Block k R × Target k → ℂ) :
    weight (seen (rawQuery V d) (closeRaw B) *ᵥ w) ≤
      ((k : ℝ)⁻¹ * a) * weight (seen (rawQuery V d) (core true (bellTest k R)) *ᵥ w) := by
  rw [fresh_score, fresh_score V d (core true _), mul_left_comm ((k : ℝ)⁻¹ * a)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun _ _ => close_general hb _)
    (Finset.sum_le_sum fun _ _ => close_general hb _)

namespace Geometry

def closing (G : Geometry k) (c d : Bit) (B : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix (S × Private k) (Block k R × Private k) ℂ :=
  ((1 : CMatrix S) ⊗ₖ (G.decode c)ᴴ) *
    (closeRaw B * ((1 : CMatrix (Block k R)) ⊗ₖ G.decode d))

theorem closing_seen (G : Geometry k) (V : Basis k) (c d : Bit)
    (B : Matrix (S × Fin k) (R × Fin k) ℂ) (w : Block k R × Target k → ℂ) :
    weight (seen (G.kraus V) (G.closing c d B) *ᵥ w) ≤
      4 * weight (seen (rawQuery V d) (closeRaw B) *ᵥ w) := by
  rw [closing]
  apply (seen_bound _ _ ((G.decode_bound c).adjoint (by norm_num)).tensor_left w).trans
  rw [G.decode_seen]

variable {X Y : Register} {n : ℕ} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {t : Fin n} {v : Space C (Private k) (Block k R) → ℂ}

theorem closing_fresh [NeZero k] (G : Geometry k) (V : Basis k) (c d : Bit)
    (ht : b.family t = G.kraus V)
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound (k : ℝ)⁻¹ (side B))
    (hv : v ∈ sector C (Block k R) (b.before t.val)) :
    weight (touch C t (G.closing c d B) v) ≤
      (4 * ((k : ℝ)⁻¹)^3) * (weight (touch C t (G.filterTest d false (byBlock B)) v) +
        weight (touch C t (G.filterTest d true (bellTest k R)) v)) := by
  rw [← stack_weight]
  apply fresh_le _ _ hv
  intro w
  rw [ht, stack_seen, G.filter_seen, G.filter_seen, mul_assoc]
  exact (G.closing_seen V c d B w).trans (mul_le_mul_of_nonneg_left
    (raw_fresh V d hb w) (by norm_num))

theorem closing_general [NeZero k] (G : Geometry k) (V : Basis k) (c d : Bit)
    (ht : b.family t = G.kraus V) {a : ℝ}
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound a B)
    (hv : v ∈ sector C (Block k R) (b.before t.val)) :
    weight (touch C t (G.closing c d B) v) ≤
      (4 * ((k : ℝ)⁻¹ * a)) * weight (touch C t (G.filterTest d true (bellTest k R)) v) := by
  apply fresh_le _ _ hv
  intro w
  rw [ht, G.filter_seen, mul_assoc]
  exact (G.closing_seen V c d B w).trans (mul_le_mul_of_nonneg_left
    (raw_general V d hb w) (by norm_num))

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
