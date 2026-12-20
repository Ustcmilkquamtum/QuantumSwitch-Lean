import Accuracy.Lower.Frame.Port

/-!
# A sum over Bell-test ports

The local records can be arbitrary entangled states, possibly with
a spectator. The diagonal terms contribute at most k and each
off-diagonal term contributes at most one after normalization.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R]
  {c : Comb T X Y n} {a : ℝ}

private theorem count_pairs (I : Finset (Fin n)) (w : Fin n → ℝ) (a d : ℝ) :
    (∑ s ∈ I, ∑ t ∈ I, (a * ((w s + w t) / 2) + if s = t then d * a * w s else 0)) =
      a * (d + I.card) * ∑ s ∈ I, w s := by
  have he (s t : Fin n) : a * ((w s + w t) / 2) = a/2 * w s + a/2 * w t := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (f := fun s => if s ∈ I then d * a * w s else 0)
    (g := fun s => d * a * w s) (fun s hs => ite_eq_left hs)]
  simp only [← Finset.mul_sum]
  ring

theorem port_gram {C : Matrix (R × E) E ℂ} (h : Bound a C) (ha : 0 ≤ a)
    (I : Finset (Fin n)) (v : Fin n → Space c E Unit → ℂ) :
    weight (∑ s ∈ I, touch c s (port C)ᴴ (v s)) ≤
      a * ((Fintype.card R : ℝ) + I.card) * ∑ s ∈ I, weight (v s) := by
  let w s := touch c s (port C)ᴴ (v s)
  have he : weight (∑ s ∈ I, w s) = (overlap (∑ s ∈ I, w s) (∑ s ∈ I, w s)).re := by
    rw [overlap_self, Complex.ofReal_re]
  change weight (∑ s ∈ I, w s) ≤ _
  rw [he, overlap_sum_left, Complex.re_sum, ← count_pairs I (fun s => weight (v s))]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [overlap_sum_right, Complex.re_sum]
  exact Finset.sum_le_sum fun t _ => port_gram_entry h ha v s t

theorem port_bound_sum {C : Matrix (R × E) E ℂ} (h : Bound a C) (ha : 0 ≤ a)
    (I : Finset (Fin n)) (u : Space c E R → ℂ) :
    ∑ s ∈ I, weight (touch c s (port C) u) ≤
      a * ((Fintype.card R : ℝ) + I.card) * weight u := by
  let v s := touch c s (port C) u
  let z := ∑ s ∈ I, touch c s (port C)ᴴ (v s)
  let m := ∑ s ∈ I, weight (v s)
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => weight_nonneg _
  have he : overlap z u = (m : ℂ) := by
    unfold z m
    rw [overlap_sum_left, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [← touch_adjoint]
    exact overlap_self (v s)
  have hx := overlap_sq z u
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_right (port_gram h ha I v) (weight_nonneg u))
  change m ≤ _
  rcases hm.eq_or_lt with h0 | h0
  · rw [← h0]
    have := weight_nonneg u
    positivity
  · apply (mul_le_mul_iff_left₀ h0).mp
    unfold m
    nlinarith only [hy]

end QuantumSwitch.Accuracy.Lower.Frame
