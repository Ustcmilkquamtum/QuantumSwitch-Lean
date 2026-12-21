import Accuracy.Optimal.Precision.DoubleWeights
import Accuracy.Optimal.Precision.AggregateCaps

/-! # Both positive tests on the row with an early dark derivative -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem panel_pair_small (onA : Bool) (b : Bit) (v : Pair k → S.Evidence C a → ℂ) :
    testPair (S.panel C a onA b s) v ≤ 2*k * ∑ i, weight (v i) := by
  unfold testPair
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => S.panel_small C a s onA b _

theorem ref_pair_small (onA : Bool) (v : Pair k → S.Evidence C a → ℂ) :
    testRef (S.rPanel C a onA s) v ≤ 2*k * ∑ i, weight (v i) := by
  unfold testRef
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => S.ref_small C a s onA _

theorem column_small (v : Pair k → Pair k → S.Evidence C a → ℂ) :
    S.columnBill C a s v ≤ 4*k * ∑ i, ∑ j, weight (v i j) := by
  have hx (j : Pair k) := S.panel_pair_small C a s false 0 (fun i => v i j)
  have hy (i : Pair k) := S.panel_pair_small C a s false 1 (v i)
  simp only [columnBill,atX,atY,panel_B]
  refine (add_le_add (Finset.sum_le_sum fun j _ => hx j)
    (Finset.sum_le_sum fun i _ => hy i)).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  ring

theorem column_skip {u v z : Pair k → Pair k → S.Evidence C a → ℂ}
    (hp : ∀ i j, (S.law C a F).filtration.Past (atB s) (u i j))
    (hf : ∀ i j, (S.law C a F).filtration.Future (atB s+1) (v i j-z i j-u i j)) :
    S.columnBill C a s u ≤ 2*(S.columnBill C a s v + S.columnBill C a s z) := by
  have hx (j) := Filtration.skip_pair (S.Bline_local C a F s 0) (S.Bline_nonneg C a s 0)
    (fun i => (hp i j).mono (Nat.le_succ _)) (fun i => hf i j)
  have hy (i) := Filtration.skip_pair (S.Bline_local C a F s 1) (S.Bline_nonneg C a s 1)
    (fun j => (hp i j).mono (Nat.le_succ _)) (hf i)
  unfold columnBill atX atY
  refine (add_le_add (Finset.sum_le_sum fun j _ => hx j)
    (Finset.sum_le_sum fun i _ => hy i)).trans_eq ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  ring

variable (p : Trial K) {D H : ℝ} {P Q V W : CMatrix (Tape k q)}
    (hc : c ≠ e)

include hc

theorem earlyB_tests (hD : 1 ≤ D) (d : S.BLocal C a D) :
    weight (∑ t, S.earlyB C a F c e (S.state C a F p) t) ≤
      D/(k:ℝ)^5 * (2*((∑ t, S.columnBill C a t
        (fun l m => S.wFree C a F c e l m Finset.univ Finset.univ (S.state C a F p))) +
        (∑ t, S.columnBill C a t (fun l m => S.backDark C a F c e l m (S.state C a F p) t)))) := by
  have hv := S.state_initial C a F p
  rw [Filtration.Last.sum_weight Finset.univ atB atB_inj
    (fun t _ => S.earlyB_last C a F c e _ t hc hv),← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hp (i j) := S.wFree_before C a F c e i j _ hc t hv
  exact (d.double F c e t _ hc hp).trans
    (mul_le_mul_of_nonneg_left (S.column_skip C a F t hp
      (fun i j => S.w_past_future C a F c e t i j _ hc hv)) (by positivity))

theorem dark_omitted (hb : S.OrdinaryBell C a H) :
    (∑ t, S.columnBill C a t (fun l m => S.backDark C a F c e l m (S.state C a F p) t)) ≤
      4*k * (q*(tagCost K*k*(‖fee K S.B‖^2*(H*k*load q k)))) := by
  have hv := S.state_initial C a F p
  have hx (l m) := Filtration.Last.sum_weight Finset.univ atB atB_inj
    (fun i _ => S.backDark_last C a F c e i l m _ hc hv)
  have hy := S.back_weight C a F c e p hc hb
  simp only [hx] at hy
  refine (Finset.sum_le_sum fun t _ => S.column_small C a t
    (fun l m => S.backDark C a F c e l m (S.state C a F p) t)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) hy
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem dark_y (h : S.Large) (hH : 1 ≤ H) (g : S.Sector C a true 1 H P Q)
    (f : S.Sector C a false 1 H V W) :
    (∑ t, ∑ i, S.atY C a t (fun j =>
      S.wFree C a F c e i j Finset.univ Finset.univ (S.state C a F p))) ≤
      2*(H*k*load q k * ((8 * ‖fee K S.B‖^2 * (H+1) * (tagCost K+1)) *
        (q*(k:ℝ)^2*load q k)) + (k:ℝ)^2) := by
  have hL := h.size.pos_load
  exact (S.aggregate_y C a Finset.univ h hH f (by decide : 4 ≤ 56)
    (fun i j => S.rare_plainW C a F c e i j p Finset.univ Finset.univ f h)).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (S.dark_total C a F c e p hc h hH g)
        (by positivity)) le_rfl) (by norm_num))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
