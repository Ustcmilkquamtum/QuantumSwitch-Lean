import Accuracy.Optimal.Moderate.InsertScore

/-! # Summing an insertion row without a stopping projection -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

open Gaussian
variable {e : M.Event} {R : ℕ} {a c : ℝ}

theorem pack_insertion [NeZero k] (J : Finset (Fin n)) {U : Fin n → Pair k → Flow M C}
    (hfix : ∀ s ∈ J, ∀ z, firstBell e s (pack z (U s)) = pack z (U s))
    (hR : k ≤ R) (ha : 0 ≤ a)
    (h : ∀ s ∈ J, ∀ l, Cost E e R (U s l) a) :
    ∑ l, weight ((∑ s ∈ J, U s l) E) ≤
      2 * (factor k R * ∑ s ∈ J, ∑ l, weight (U s l E) +
        (k : ℝ)^2 * (n * (Real.exp (-(k : ℝ)) * (n^2 * (k^2 * (2*a)))))) := by
  have hc : (J.card : ℝ) ≤ n := by exact_mod_cast show J.card ≤ n from by simpa using J.card_le_univ
  have hx (z : Pair k) := insertion J (U := fun s => pack z (U s))
    (fun s hs => hfix s hs z) hR
    (Cost.finite J (show 0 ≤ (k : ℝ)^2 * (2*a) by positivity)
      (fun s hs => Cost.pack z ha (h s hs)) hc)
  rw [← pack_weight E (fun l => ∑ s ∈ J, U s l)]
  simp only [pack_sum J U]
  refine le_trans (Finset.sum_le_sum fun z _ => hx z) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,← sq]
  simp only [pack_weight,le_refl]

theorem fixed_mark [NeZero k] (a e : M.Event) (hs : s ≠ t) (z : Pair k)
    (U : Pair k → Flow M C) :
    let H := fun l => firstBell a t (∑ q, mark e s l q (U q))
    firstBell e s (pack z H) = pack z H := by
  let W := ∑ q, centered (half s) q (gate e s (U q))
  have hx : gate e s (firstBell a t W) = firstBell a t W := by
    rw [← firstBell_gate]
    simp only [W,map_sum,← centered_gate,gate_idem]
  have he (l : Pair k) : firstBell a t (∑ q, mark e s l q (U q)) =
      unit (stored s) l (firstBell a t W) := by
    rw [unit_firstBell a (by simp [stored,ref]) (by simp [stored,hs])]
    simp only [W,map_sum,mark_swap]
  intro H
  have he' : H = fun l => unit (stored s) l (firstBell a t W) := funext he
  rw [he']
  exact packed_fixed hx z

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
