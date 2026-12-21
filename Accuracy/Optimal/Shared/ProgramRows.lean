import Accuracy.Optimal.Shared.ProgramQuadratic

/-!
# Integrated row bound for arbitrary spectator histories

The polynomial, the two projected output coordinates, and the retired
directions can all depend on the history. The hypothesis uses one
common direction in the scalar tilt, chosen before summing histories.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Lower.Frame Moments Moments.Layers

variable {k : ℕ} [NeZero k] {R : ℕ} {τ η : ℝ} {J : Type} [Fintype J]

omit [NeZero k] in
theorem shiftedCost_sum (F : RowRule (Fin k) (Fintype.card (Fin k)+1))
    (D : J → Bit → CMatrix (Fin k)) (P : J → CMatrix (Data k) → ℝ)
    (hr : k ≤ R) (ht : 0 < τ) (htb : τ ≤ 1/4) (hb : η ≤ 1/4)
    (hm : ∀ g (w : Fin k → ℂ), lengthSq w = 1 →
      ∑ z, groupPenalty R η (D z g) w * P z (groupShift g w τ) ≤ Real.exp (2*η*R)) :
    ∑ z, shiftedCost F R τ η (D z) (P z) ≤ 2 * Real.exp (2*R) := by
  unfold shiftedCost
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Bit, Real.exp (2*R) := by
      refine Finset.sum_le_sum fun g _ => ?_
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ j, F.weight j * Real.exp (2*R) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.mul_sum,← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (F.weight_nonneg j)
          have hs : 0 ≤ ((1-τ)⁻¹)^(2*k) := by
            exact pow_nonneg (inv_nonneg.mpr (by linarith)) _
          exact (mul_le_mul_of_nonneg_left (hm g _ (F.unit j)) hs).trans
            (program_moment_cost hr ht.le htb hb)
        _ = _ := by rw [← Finset.sum_mul,F.weight_sum,one_mul]
    _ = _ := by simp [Bit,two_mul]

theorem polynomial_row_int (f : CMatrix (Data k) → Fin k → ℂ)
    (hf : ∀ x, Algebraic (fun U => f U x)) (c e : Bit) (A B : CMatrix (Fin k)) :
    Integrable (fun V : Basis k => weight (f V.val)) unitaryHaarMeasure ∧
    Integrable (fun V => weight (derivativeRow c e A B (fun U => f U.val) V))
      unitaryHaarMeasure := by
  obtain ⟨L,a,M,h⟩ := realize f hf
  have hi (N : Matrix (L.Space (Data k)) (Fin k) ℂ) :
      Integrable (fun V => weight (onFrame a N V)) unitaryHaarMeasure := by
    unfold weight
    exact integrable_finsetSum _ fun i _ =>
      ((onFrame_regular a N i).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h' : f = sample a M := funext h
  rw [h']
  refine ⟨hi M,?_⟩
  have he := hi (L.markedSum (rowLeft c) (rowRight e) (rowFilter A B) M)
  simp_rw [marked_sample] at he
  exact he

theorem row_error_cost (hr : 0 < R) (ht : 0 < τ) :
    (32/τ)^2 * Real.exp (-3*R) * (2 * Real.exp (2*R)) ≤
      (112/τ * R)^2 * Real.exp (-(R : ℝ)) := by
  have hh : Real.exp (-3*R) * Real.exp (2*R) = Real.exp (-(R : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : (32/τ)^2 * 2 ≤ (112/τ * R)^2 := by
    have he : 1 ≤ (R : ℝ) := by exact_mod_cast hr
    field_simp
    nlinarith
  calc
    _ = ((32/τ)^2 * 2) * (Real.exp (-3*R) * Real.exp (2*R)) := by ring
    _ ≤ _ := by rw [hh]; exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem program_derivative_row
    (f : J → CMatrix (Data k) → Fin k → ℂ) (hf : ∀ z x, Algebraic (fun U => f z U x))
    {D Q X : J → Bit → CMatrix (Fin k)} (hd : ∀ z g, 0 ≤ D z g)
    (hc : ∀ z g, (D z g).trace.re ≤ k) (hq : ∀ z g, IsStarProjection (Q z g))
    (he : ∀ z g, D z g * Q z g = 0) (hx : ∀ z g, IsStarProjection (X z g))
    (hs : ∀ z g, (Q z g)ᵀ * X z g = X z g)
    (hr : k ≤ R) (ht : 0 < τ) (htb : τ ≤ 1/4) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    {c e : Bit} (hne : c ≠ e)
    (hm : ∀ g (w : Fin k → ℂ), lengthSq w = 1 →
      ∑ z, groupPenalty R η (D z g) w *
        (∫ V : Basis k, weight (f z (V.val * groupShift g w τ)) ∂unitaryHaarMeasure) ≤
          Real.exp (2*η*R)) :
    (∫ V : Basis k, ∑ z, weight (derivativeRow c e (X z c) (X z e)
      (fun U => f z U.val) V) ∂unitaryHaarMeasure) ≤
      (112/τ * R)^2 * ((∫ V : Basis k, ∑ z, weight (f z V.val) ∂unitaryHaarMeasure) +
        Real.exp (-(R : ℝ))) := by
  obtain ⟨F⟩ := rowRule_exists (Fin k) (Fintype.card (Fin k)+1)
  have hm' := shiftedCost_sum F D (fun z => sampleCost (f z)) hr ht htb hb hm
  have hi (z : J) := polynomial_row_int (f z) (hf z) c e (X z c) (X z e)
  rw [integral_finsetSum _ fun z _ => (hi z).2,integral_finsetSum _ fun z _ => (hi z).1]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    polynomial_row_bound F (f z) (hf z) (hd z) (hc z) (hq z) (he z)
      (hx z) (hs z) hr ht htb ha hb hne
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hl
  refine le_trans hl ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hm' (by positivity)).trans
    (row_error_cost (lt_of_lt_of_le (NeZero.pos k) hr) ht)

end QuantumSwitch.Accuracy.Optimal.Shared
