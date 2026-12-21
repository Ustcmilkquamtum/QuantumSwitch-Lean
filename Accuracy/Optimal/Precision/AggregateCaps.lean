import Accuracy.Optimal.Precision.DirectWeights

/-! # Summing sector bounds for the free rows -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem sum_pair_cap {A : ℝ} {f g : Pair k → ℝ}
    (h : ∀ i, f i ≤ 2*(A*g i+1)) :
    (∑ i, f i) ≤ 2*(A*(∑ i, g i)+(k:ℝ)^2) := by
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [Pair,Fintype.card_prod,pow_two]

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) (T : Finset (Fin q)) {H : ℝ} {P Q : CMatrix (Tape k q)}
    (h : S.Large) (hH : 1 ≤ H) (g : S.Sector C a false 1 H P Q)

include h hH g

theorem aggregate_ref {n : ℕ} (hn : 4 ≤ n)
    {v : Pair k → Pair k → S.Evidence C a → ℂ}
    (hv : ∀ i j, Rare q n (S.takeTape C a false P) (v i j)) :
    (∑ t ∈ T, ∑ j, S.atRef C a t (fun i => v i j)) ≤
      2*(H*k*load q k * (∑ i, ∑ j, weight (v i j)) + (k:ℝ)^2) := by
  simp only [atRef,rPanel_B]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => weight (v i j))]
  exact sum_pair_cap (fun j => S.ref_pair_budget C a h.size hH T g hn (fun i => hv i j))

theorem aggregate_y {n : ℕ} (hn : 4 ≤ n)
    {v : Pair k → Pair k → S.Evidence C a → ℂ}
    (hv : ∀ i j, Rare q n (S.takeTape C a false P) (v i j)) :
    (∑ t ∈ T, ∑ i, S.atY C a t (v i)) ≤
      2*(H*k*load q k * (∑ i, ∑ j, weight (v i j)) + (k:ℝ)^2) := by
  simp only [atY,panel_B]
  rw [Finset.sum_comm]
  exact sum_pair_cap (fun i => S.pair_budget C a g h.size hH T hn (hv i))

theorem ref_a_total (hc : c ≠ e) :
    (∑ t ∈ T, ∑ m, S.atRef C a t
      (fun l => S.aFree C a c e l m Finset.univ (S.state C a F p))) ≤
      2*(H*k*load q k * (q*(‖fee K S.B‖^2 * (k:ℝ)^2)) + (k:ℝ)^2) := by
  have hL := h.size.pos_load
  exact (S.aggregate_ref C a T h hH g (by decide : 4 ≤ 60)
    (fun i j => S.rare_plainA C a F c e i j p Finset.univ g h)).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (S.free_a_total C a F c e Finset.univ p hc)
        (by positivity)) le_rfl) (by norm_num))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
