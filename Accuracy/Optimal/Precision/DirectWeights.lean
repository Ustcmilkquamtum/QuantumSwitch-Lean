import Accuracy.Optimal.Precision.PanelBudget
import Accuracy.Optimal.Precision.ALocal
import Accuracy.Optimal.Precision.PanelLocal

/-! # Free indices on rows with one A mark or one differentiation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {q : ℕ} {X : Type} [Fintype X] {I : Type} [Fintype I]

theorem sum_slots {D : Finset (Fin q)} {f : Fin q → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ i ∈ D, f i ≤ B) :
    (∑ i ∈ D, f i) ≤ q*B := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))) hb

theorem row_weight {F : Filtration X} {D : Finset (Fin q)}
    {t : Fin q → ℕ} (ht : Injective t) {f : I → Fin q → X → ℂ}
    (h : ∀ i s, s ∈ D → F.Last (t s) (f i s)) :
    (∑ i, weight (∑ s ∈ D, f i s)) =
      ∑ s ∈ D, ∑ i, weight (f i s) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Filtration.Last.sum_weight D t ht (h i)

open Moments Transcript World PhysicalPlan

namespace Setting

variable {R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (I : Finset (Fin q)) (p : Trial K)
    {H : ℝ} (hc : c ≠ e)

include hc

theorem free_u (hb : S.OrdinaryBell C a H) :
    (∑ l, weight (S.uFree C a c e l I (S.state C a F p))) ≤
      ‖fee K S.B‖^2 * (H*k*load q k) := by
  have hv := S.state_initial C a F p
  simp only [uFree]
  rw [row_weight atA_inj (F := (S.law C a F).filtration)
    (fun i s _ => (S.rowA_mark C a F c e s i hc).new (hv.mono (Nat.zero_le _)))]
  refine (Finset.sum_le_sum (fun t _ => S.rowA_free C a c e t _)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun i _ _ => S.refA_nonneg C a i _)).trans (hb p F)

theorem free_a :
    (∑ l, ∑ m, weight (S.aFree C a c e l m I (S.state C a F p))) ≤
      I.card * (‖fee K S.B‖^2 * (k:ℝ)^2) := by
  have hv := S.state_initial C a F p
  have he (i : Pair k) :
      (∑ m, weight (S.aFree C a c e i m I (S.state C a F p))) =
      ∑ t ∈ I, ∑ m, weight (S.atomA C a c e t i m *ᵥ S.state C a F p) :=
    row_weight atA_inj (F := (S.law C a F).filtration)
      (fun m t _ => (S.mark_left C a F c e t i m 1 hc).new (hv.mono (Nat.zero_le _)))
  simp only [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun t _ => S.atomA_free C a c e t _)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,state_mass,mul_one]
  exact le_rfl

theorem free_a_total :
    (∑ l, ∑ m, weight (S.aFree C a c e l m I (S.state C a F p))) ≤
      q * (‖fee K S.B‖^2 * (k:ℝ)^2) :=
  (S.free_a C a F c e I p hc).trans
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))) (by positivity))

theorem free_dark :
    (∑ m, weight (S.bFree C a F c e m I (S.state C a F p))) ≤
      q * (tagCost K*k) := by
  have hv := S.state_initial C a F p
  simp only [bFree]
  rw [row_weight atB_inj (F := (S.law C a F).filtration)
    (fun m t _ => (S.deltaB_mark C a F c e t m hc).new (hv.mono (Nat.zero_le _)))]
  refine sum_slots (mul_nonneg (tagCost_nn K) (Nat.cast_nonneg _)) fun i _ => ?_
  simpa only [state_mass,mul_one] using! (S.normDark C a F c e i).free (S.state C a F p)

theorem free_diff (h : S.Large) :
    (∑ m, weight (S.freeD C a F c e m I (S.state C a F p))) ≤
      4 * (q * (tagCost K*k)) := by
  let F' := (S.law C a F).filtration
  let v := S.state C a F p
  have hv := S.state_initial C a F p
  let A := fun m s => S.deltaFirst C a F c e s m *ᵥ v
  let B := fun m s => S.deltaLast C a F c e s m *ᵥ v
  have hA (m s) (_ : s ∈ I) : F'.Last (atA s) (A m s) :=
    (S.deltaFirst_mark C a F c e s m).new (hv.mono (Nat.zero_le _))
  have hB (m s) (_ : s ∈ I) : F'.Last (atB s) (B m s) :=
    (S.deltaLast_mark C a F c e s m hc).new (hv.mono (Nat.zero_le _))
  have hn := mul_nonneg (tagCost_nn K) (Nat.cast_nonneg (α := ℝ) k)
  have hx : (∑ m, weight (∑ s ∈ I, A m s)) ≤ q*(tagCost K*k) := by
    rw [row_weight atA_inj hA]
    refine sum_slots hn fun s _ => ?_
    simpa only [A,v,state_mass,mul_one] using!
      (S.normFirst C a F c e s).free (S.state C a F p)
  have hy : (∑ m, weight (∑ s ∈ I, B m s)) ≤ q*(tagCost K*k) := by
    rw [row_weight atB_inj hB]
    refine sum_slots hn fun s _ => ?_
    simpa only [B,v,state_mass,mul_one] using!
      (S.normLast C a F c e s h.size.load h.allowed hc).free (S.state C a F p)
  simp only [freeD,differences,Matrix.add_mulVec,Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun m _ =>
    weight_add_le (∑ s ∈ I, A m s) (∑ s ∈ I, B m s))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [hx,hy]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
