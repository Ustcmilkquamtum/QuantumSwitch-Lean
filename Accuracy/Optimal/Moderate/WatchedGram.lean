import Accuracy.Optimal.Moderate.Watched

/-! # The centered trace vanishes and the unit Gram matrix costs one over k -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

namespace Flow

variable [NeZero k] {F G H I : Flow M C}

variable {d : Bit} {e : M.Event} {p : ℝ} {W : Basis k}

variable (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
  (hm : s.val < m) (hn : m ≤ n)
include hp hb hm hn

theorem centered_zero (hF : F ∈ watched C D b s e d) (hG : G ∈ watched C D b s e d)
    (q : Pair k) :
    let E := Ensemble.run M C D m
    overlap (F E) (centered (half s) q G E) = 0 := by
  intro E
  rw [centered_apply,Pi.sub_apply,Pi.smul_apply,overlap_sub_right,overlap_smul_right,
    watch_trace hp hb hF hG q hm hn,sub_self]

theorem centered_early (he : Announces e s d) (hF : Early D b s F)
    (hG : G ∈ watched C D b s e d) (q : Pair k) :
    let E := Ensemble.run M C D m
    overlap (F E) (centered (half s) q G E) = 0 := by
  have h := centered_zero hp hb hm hn (watch hF he) hG q
  dsimp only at h ⊢
  rw [← gate_adj,← centered_gate,hG.2.1] at h
  exact h

theorem unit_pair (hF : F ∈ watched C D b s e d) (hG : G ∈ watched C D b s e d)
    (q l : Pair k) :
    let E := Ensemble.run M C D m
    overlap (unit (half s) q F E) (unit (half s) l G E) =
      if q = l then (k : ℂ)⁻¹ * overlap (F E) (G E) else 0 := by
  intro E
  have h := unit_adj E (half s) q.swap F (unit (half s) l G)
  rw [Prod.swap_swap,unit_mul] at h
  rw [← h,Prod.snd_swap,Prod.fst_swap]
  by_cases hq : q.1 = l.1
  · rw [ite_eq_left hq,watch_trace hp hb hF hG _ hm hn]
    simp [trUnit,Prod.ext_iff,hq,ite_mul,E]
  · simp [hq,Prod.ext_iff]

theorem fresh_column {U : Pair k → Flow M C} (hU : ∀ q, U q ∈ watched C D b s e d) :
    let E := Ensemble.run M C D m
    weight (∑ q, centered (half s) q (U q) E) ≤ (k : ℝ)⁻¹ * ∑ q, weight (U q E) := by
  intro E
  let A := ∑ q, trUnit q • U q
  let B := ∑ q, centered (half s) q (U q)
  have hA : A ∈ watched C D b s e d :=
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hU q)
  have hB : overlap (A E) (B E) = 0 := by
    rw [show B E = ∑ q, centered (half s) q (U q) E by simp only [B,Finset.sum_apply],
      overlap_sum_right]
    exact Finset.sum_eq_zero fun q _ => centered_zero hp hb hm hn hA (hU q) q
  have he : A E + B E = ∑ q, unit (half s) q (U q) E := by
    simp only [B,A,centered_apply,Finset.sum_apply,Pi.sub_apply,Finset.sum_sub_distrib,
      add_sub_cancel]
  have hle : weight (B E) ≤ weight (A E + B E) := by
    rw [weight_add_orthogonal hB]
    exact le_add_of_nonneg_left (weight_nonneg _)
  rw [he,weight_sum _ _ (fun i _ j _ h => (unit_pair hp hb hm hn (hU i) (hU j) i j).trans
    (ite_eq_right h))] at hle
  change weight (∑ q, centered (half s) q (U q) E) ≤ _
  have hBE : B E = ∑ q, centered (half s) q (U q) E := by simp only [B,Finset.sum_apply]
  rw [← hBE,Finset.mul_sum]
  refine hle.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
  apply Complex.ofReal_injective
  simpa only [ite_true,overlap_self,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    using unit_pair hp hb hm hn (hU q) (hU q) q q

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
