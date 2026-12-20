import Accuracy.Lower.Normalization
import Accuracy.Lower.Budget

/-!
# Ordered insertion estimate along the complete adaptive tree

This is the squared-norm stopping estimate in §5.1, proved by carrying
the three partially marked amplitudes through every possible next step.
The bound is uniform over every dimension of the internal memory.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open QIT Matrix

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

namespace Plan

def flow (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ)
    (x b v : X → ℂ) (k : t.env) : Y → ℂ :=
  t.base (probe A z) k *ᵥ x +
    t.once (other A) e (probe A z) k *ᵥ b +
    t.twice A e (probe A z) k *ᵥ v

theorem flow_first {s : S} {R : Register} {next : Tree (Qubit.tensor R) Y Ω}
    (t : Plan next) (hs : s ∉ Ω) (A : S → Bool) (ha : A s = true) (e : Bool)
    (z : ℂ) (x b v : Bit × R → ℂ) (k : t.env) (r : Bit) :
    (query s hs R t).flow A e z x b v (k,r) =
      t.flow A e z (memory R (tilt z) r *ᵥ x)
        (memory R (tilt z) r *ᵥ b + memory R (mark e (tilt z)) r *ᵥ v)
        (memory R (tilt z) r *ᵥ v) k := by
  simp [flow, base, once, twice, probe, other, ha, joinK,
    Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel

theorem flow_last {s : S} {R : Register} {next : Tree (Qubit.tensor R) Y Ω}
    (t : Plan next) (hs : s ∉ Ω) (A : S → Bool) (ha : A s = false) (e : Bool)
    (z : ℂ) (x b v : Bit × R → ℂ) (k : t.env) (r : Bit) :
    (query s hs R t).flow A e z x b v (k,r) =
      t.flow A e z (memory R plain r *ᵥ x + memory R (mark e plain) r *ᵥ b)
        (memory R plain r *ᵥ b) (memory R plain r *ᵥ v) k := by
  simp [flow, base, once, twice, probe, other, ha, joinK,
    Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel

theorem flow_bound (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ)
    (x b v : X → ℂ) :
    ∑ k, weight (t.flow A e z x b v k) ≤
      budget z (names A Ω).card (names (other A) Ω).card x b v := by
  induction t with
  | finish D U hu =>
    simpa [flow, base, once, twice, budget, names] using (weight_channel U hu x).le
  | @query Y Ω s hs R next child ih =>
    have out (P : S → Bool) : s ∉ names P Ω := fun h => hs (names_sub _ _ h)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    cases h : A s
    · have h' : other A s = true := by simp [other, h]
      rw [names_skip A Ω h, names_insert (other A) Ω h',
        Finset.card_insert_of_notMem (out _)]
      refine le_trans ?_ (budget_last z _ _ e x b v)
      refine Finset.sum_le_sum fun r _ => ?_
      simp only [flow_last child hs A h]
      exact ih _ _ _
    · have h' : other A s = false := by simp [other, h]
      rw [names_insert A Ω h, names_skip (other A) Ω h',
        Finset.card_insert_of_notMem (out _)]
      refine le_trans ?_ (budget_first z _ _ e x b v)
      refine Finset.sum_le_sum fun r _ => ?_
      simp only [flow_first child hs A h]
      exact ih _ _ _
  | branch M U hu child ih =>
    rw [Fintype.sum_sigma, ← budget_branch M U hu]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa only [flow, base, once, twice, joinK, ← Matrix.mulVec_mulVec] using
      ih i (U i k *ᵥ x) (U i k *ᵥ b) (U i k *ᵥ v)

theorem twice_bound (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ) (x : X) (y : Y) :
    weight (fun k => t.twice A e (probe A z) k y x) ≤
      gain z ^ (names A Ω).card * ((names (other A) Ω).card * (3 * (names A Ω).card)) := by
  have hx : weight (Pi.single x (1 : ℂ)) = 1 := by
    unfold weight
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have h := t.flow_bound A e z 0 0 (Pi.single x 1)
  simp only [flow, Matrix.mulVec_zero, zero_add, Matrix.mulVec_single_one, budget,
    hx, weight_zero, mul_one] at h
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun k _ => ?_
  exact Finset.single_le_sum (f := fun i => ‖t.twice A e (probe A z) k i x‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ y)

end Plan
end QuantumSwitch.Accuracy.Lower
