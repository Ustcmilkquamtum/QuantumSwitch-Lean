import Accuracy.Optimal.Moderate.FirstScore

/-!
# Exchanging a matrix-unit index with the reference

Repacking is an exact norm-preserving operation, summed over the old
reference and the second matrix index. A row of insertions becomes a
family supported on ordinary Bell tests of the new reference.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

def pack (z : Pair k) (U : Pair k → Flow M C) : Flow M C :=
  ∑ i, unit ref (i,z.1) (U (i,z.2))

theorem pack_sum {T : Type} (J : Finset T) (V : T → Pair k → Flow M C) (z : Pair k) :
    pack z (fun q => ∑ t ∈ J, V t q) = ∑ t ∈ J, pack z (V t) := by
  simp only [pack,map_sum]
  rw [Finset.sum_comm]

theorem pack_weight (E : Ensemble M C) (U : Pair k → Flow M C) :
    ∑ z, weight (pack z U E) = ∑ l, weight (U l E) := by
  have h (z : Pair k) : weight (pack z U E) =
      ∑ i, weight (unit ref (i,z.1) (U (i,z.2)) E) := by
    rw [pack,Finset.sum_apply]
    refine weight_sum _ _ ?_
    intro i _ j _ h
    have g := unit_adj E ref (z.1,i) (U (i,z.2)) (unit ref (j,z.1) (U (j,z.2)))
    rw [unit_mul,ite_eq_right h] at g
    exact g.symm.trans (by simp)
  have hs (i : Fin k) (V : Flow M C) :
      ∑ j, weight (unit ref (i,j) V E) = weight (V E) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,← overlap_self]
    have e (j : Fin k) : (weight (unit ref (i,j) V E) : ℂ) =
        overlap (V E) (unit ref (j,j) V E) := by
      have g := unit_adj E ref (j,i) V (unit ref (i,j) V)
      rw [unit_mul,ite_eq_left rfl] at g
      exact (overlap_self _).symm.trans g.symm
    have he : ∑ j, unit ref (j,j) V E = V E := by
      simpa only [Finset.sum_apply] using congrFun (unit_sum ref V) E
    simp only [e,← overlap_sum_right,he]
  simp only [h,Fintype.sum_prod_type]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => weight (U (i,j) E))]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; simp only [hs]

theorem packed_fixed [NeZero k] {e : M.Event} (hF : gate e s F = F)
    (z : Pair k) :
    let G := pack z (fun l => unit (stored s) l F)
    firstBell e s G = G := by
  intro G
  have h (a b : Fin k) : unit ref (a,b) (unit (stored s) (a,b) (gate e s G)) =
      unit ref (a,z.1) (unit (stored s) (a,z.2) F) := by
    have he (i : Fin k) : unit ref (a,b) (unit (stored s) (a,b)
        (gate e s (unit ref (i,z.1) (unit (stored s) (i,z.2) F)))) =
        if i = b then unit ref (a,z.1) (unit (stored s) (a,z.2) F) else 0 := by
      rw [← unit_gate,← unit_gate,hF,unit_comm (show stored s ≠ ref by simp [stored,ref]),
        unit_mul,unit_mul]
      by_cases hb : i = b
      · simp [hb]
      · simp [hb,Ne.symm hb]
    simp only [G,pack,map_sum,he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [firstBell_apply,Fintype.sum_prod_type]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,← Finset.smul_sum,smul_smul,
    inv_mul_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast NeZero.ne k),one_smul]
  rfl

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
