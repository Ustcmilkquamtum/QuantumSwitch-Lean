import Accuracy.Optimal.Moderate.UnitAlgebra

/-! # Traceless matrix units on arbitrary private coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

def trUnit (p : Pair k) : ℂ := if p.1 = p.2 then (k : ℂ)⁻¹ else 0

@[simp] theorem trUnit_swap (p : Pair k) : trUnit p.swap = trUnit p := by
  simp [trUnit,eq_comm]

@[simp] theorem trUnit_conj (p : Pair k) : conj (trUnit p) = trUnit p := by
  unfold trUnit
  split <;> simp

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

def centered (j : Site n) (p : Pair k) : Module.End ℂ (Flow M C) :=
  unit j p - trUnit p • 1

theorem centered_apply (j : Site n) (p : Pair k) (F : Flow M C) :
    centered j p F = unit j p F - trUnit p • F := rfl

theorem centered_local [NeZero k] (h : t.val < m) (p : Pair k) :
    Local m (centered (M := M) (C := C) (half t) p) :=
  (second_local h p).sub (Local.identity.smul _)

theorem centered_adj (E : Ensemble M C) (j : Site n) (p : Pair k) (F G : Flow M C) :
    overlap (F E) (centered j p G E) = overlap (centered j p.swap F E) (G E) := by
  rw [centered_apply,centered_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    overlap_sub_right,overlap_sub_left,overlap_smul_right,overlap_smul_left,unit_adj,
    trUnit_conj,trUnit_swap]

theorem centered_gate (j : Site n) (p : Pair k) (e : M.Event) (s : Fin n)
    (F : Flow M C) : centered j p (gate e s F) = gate e s (centered j p F) := by
  rw [centered_apply,centered_apply,unit_gate,map_sub,map_smul]

theorem centered_unit (h : i ≠ j) (p q : Pair k) (F : Flow M C) :
    centered i p (unit j q F) = unit j q (centered i p F) := by
  rw [centered_apply,centered_apply,unit_comm h,map_sub,map_smul]

theorem centered_comm (h : i ≠ j) (p q : Pair k) (F : Flow M C) :
    centered i p (centered j q F) = centered j q (centered i p F) := by
  rw [centered_apply j,centered_apply j,map_sub,map_smul,centered_unit h]

theorem centered_sum [NeZero k] (j : Site n) (F : Flow M C) :
    ∑ i, centered j (i,i) F = 0 := by
  have h : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [centered_apply,trUnit,ite_true,Finset.sum_sub_distrib,unit_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_inv_cancel₀ h,one_smul,sub_self]

theorem gate_weight (E : Ensemble M C) (e : M.Event) (s : Fin n) (F : Flow M C) :
    weight (gate e s F E) ≤ weight (F E) := by
  rw [E.split_weight,E.split_weight (F E)]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [gate_part]
  split
  · exact le_rfl
  · rw [weight_zero]; exact weight_nonneg _

theorem unit_weight (E : Ensemble M C) (i : Site n) (p : Pair k) (F : Flow M C) :
    weight (unit i p F E) ≤ weight (F E) := by
  have h (q : Pair k) : overlap (F E) (unit i (q.2,q.2) F E) = weight (unit i q F E) := by
    have ht := unit_adj E i q.swap F (unit i q F)
    simp only [unit_mul,ite_true,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,overlap_self] at ht
    exact ht
  have hx := h p
  rw [unit_adj] at hx
  have he := h (p.2,p.2)
  have hv : weight (unit i (p.2,p.2) F E) = weight (unit i p F E) :=
    Complex.ofReal_injective (he.symm.trans (h p))
  have h1 := congrArg Complex.re hx
  rw [Complex.ofReal_re] at h1
  have h2 := overlap_re_le (unit i (p.2,p.2) F E) (F E)
  rw [hv] at h2
  change (overlap (unit i (p.2,p.2) F E) (F E)).re = weight (unit i p F E) at h1
  linarith only [h1,h2]

theorem unit_total (E : Ensemble M C) (i : Site n) (F : Flow M C) :
    ∑ p, weight (unit i p F E) = k * weight (F E) := by
  have h (p : Pair k) : (weight (unit i p F E) : ℂ) =
      overlap (F E) (unit i (p.2,p.2) F E) := by
    have ht := unit_adj E i p.swap F (unit i p F)
    simp only [unit_mul,ite_true,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,overlap_self] at ht
    exact ht.symm
  have hs : ∑ j, unit i (j,j) F E = F E := by
    simpa only [Finset.sum_apply] using congrFun (unit_sum i F) E
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,h,Fintype.sum_prod_type,← overlap_sum_right,
    hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    overlap_self,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast]

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
