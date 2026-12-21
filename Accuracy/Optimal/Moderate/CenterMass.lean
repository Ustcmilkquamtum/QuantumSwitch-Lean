import Accuracy.Optimal.Moderate.Pulse

/-! # Row and column norms of the centered insertions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

theorem adjoint_row {X L : Type} [Fintype X] [Fintype L]
    {a : ℝ} (ha : 0 ≤ a) (U V W : L → X → ℂ)
    (hp : ∀ i, overlap (∑ j, U j) (U i) = overlap (W i) (V i))
    (hw : ∑ i, weight (W i) ≤ a * weight (∑ i, U i)) :
    weight (∑ i, U i) ≤ a * ∑ i, weight (V i) := by
  have he : overlap (fun z : L × X => W z.1 z.2) (fun z => V z.1 z.2) =
      weight (∑ j, U j) := by
    rw [← overlap_self]
    have h : overlap (fun z : L × X => W z.1 z.2) (fun z => V z.1 z.2) =
        ∑ i, overlap (W i) (V i) := Fintype.sum_prod_type _
    rw [h]
    simp only [← hp,← overlap_sum_right]
  have h := overlap_sq (fun z : L × X => W z.1 z.2) (fun z => V z.1 z.2)
  rw [he,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _),weight_prod,weight_prod
    (fun z : L × X => V z.1 z.2)] at h
  have hh : weight (∑ i, U i)^2 ≤ (a * weight (∑ i, U i)) * ∑ i, weight (V i) :=
    h.trans (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => weight_nonneg _))
  rcases (weight_nonneg (∑ i, U i)).eq_or_lt with h0|h0
  · rw [← h0]
    have hw' := Finset.sum_nonneg (s := Finset.univ) fun i _ => weight_nonneg (V i)
    exact mul_nonneg ha hw'
  apply le_of_mul_le_mul_left _ h0
  nlinarith only [hh]

namespace Flow

variable [NeZero k]

theorem centered_total (E : Ensemble M C) (i : Site n) (F : Flow M C) :
    ∑ p, weight (centered i p F E) ≤ 4 * k * weight (F E) := by
  have hd : ∑ p : Pair k, weight (trUnit p • F E) ≤ (k : ℝ) * weight (F E) := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
    have hh : ‖(k : ℂ)⁻¹‖^2 ≤ 1 := by
      rw [norm_inv,Complex.norm_natCast]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk)
    rw [Fintype.sum_prod_type]
    have he (a : Fin k) : ∑ b : Fin k, weight (trUnit (a,b) • F E) ≤ weight (F E) := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),trUnit,ite_eq_left rfl,weight_scale]
      · exact mul_le_of_le_one_left (weight_nonneg _) hh
      · intro b _ hb
        simp [trUnit,Ne.symm hb]
    refine (Finset.sum_le_sum fun i _ => he i).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have he (p : Pair k) : weight (centered i p F E) ≤
      2 * (weight (unit i p F E) + weight (trUnit p • F E)) := by
    rw [centered_apply,Pi.sub_apply,Pi.smul_apply,sub_eq_add_neg]
    have hn (u : E.Slice) : weight (-u) = weight u := by simp [weight]
    simpa only [hn] using weight_add_le (unit i p F E) (-(trUnit p • F E))
  refine le_trans (Finset.sum_le_sum fun p _ => he p) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,unit_total]
  linarith only [hd]

theorem centered_row (E : Ensemble M C) (i : Site n) (F : Pair k → Flow M C) :
    weight (∑ p, centered i p (F p) E) ≤ 4 * k * ∑ p, weight (F p E) := by
  let G := ∑ p, centered i p (F p)
  refine adjoint_row (by positivity) _ _ (fun p => centered i p.swap G E) ?_ ?_
  · intro p
    simpa only [G,Finset.sum_apply] using centered_adj E i p G (F p)
  · rw [show ∑ p : Pair k, weight (centered i p.swap G E) = ∑ p, weight (centered i p G E)
        from (Equiv.prodComm _ _).sum_comp (fun p => weight (centered i p G E))]
    simpa only [G,Finset.sum_apply] using centered_total E i G

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
