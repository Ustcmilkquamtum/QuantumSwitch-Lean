import Accuracy.Optimal.Precision.DoubleDark

/-! # The total energy of the dark derivative with a free A transfer -/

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

variable (p : Trial K) {H : ℝ} {P Q : CMatrix (Tape k q)}
    (hc : c ≠ e)

include hc

theorem front_one (v : S.Evidence C a → ℂ) (hv : (S.law C a F).filtration.Past 0 v) :
    (∑ l, weight (S.frontDark C a F c e l m v s)) ≤
      ‖fee K S.B‖^2 *
        testReal (S.refA C a s) (S.bFree C a F c e m Finset.univ v) := by
  refine (S.rowA_free C a c e s _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Filtration.extend_ref (S.refA_local C a F s) (S.refA_nonneg C a s)
    ((S.bFree_past C a F c e m (Finset.Iio s) v hc
      (fun i hi => timeB_earlier i s (Finset.mem_Iio.mp hi)) hv).mono (Nat.le_succ _))
    (S.future_dark C a F c e s m v hc hv)

theorem front_weight (h : S.Large) (hH : 1 ≤ H) (g : S.Sector C a true 1 H P Q) :
    (∑ l, ∑ m, weight (∑ s, S.frontDark C a F c e l m (S.state C a F p) s)) ≤
      ‖fee K S.B‖^2 * (2*(H*k*load q k*(q*(tagCost K*k))+1)) := by
  let v := S.state C a F p
  have hv := S.state_initial C a F p
  have hm (l m) := Filtration.Last.sum_weight Finset.univ atA atA_inj
    (fun i _ => S.frontDark_last C a F c e i l m v hc hv)
  have h1 := S.ref_pair_budget C a h.size hH Finset.univ g (by decide : 4 ≤ 62)
    (fun m => S.rare_bFree C a F c e m p Finset.univ g h)
  simp only [← S.rPanel_A C a] at h1
  unfold v at hm
  simp only [hm]
  rw [Finset.sum_comm]
  have h2 (m : Pair k) :
      (∑ l, ∑ s, weight (S.frontDark C a F c e l m v s)) ≤
      ‖fee K S.B‖^2 * ∑ s, testReal (S.refA C a s)
         (S.bFree C a F c e m Finset.univ v) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => S.front_one C a F c e i m hc v hv
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
  have hl := h.size.pos_load
  gcongr
  exact S.free_dark C a F c e Finset.univ p hc

theorem back_weight (hb : S.OrdinaryBell C a H) :
    (∑ l, ∑ m, weight (∑ s, S.backDark C a F c e l m (S.state C a F p) s)) ≤
      q*(tagCost K*k*(‖fee K S.B‖^2*(H*k*load q k))) := by
  have hv := S.state_initial C a F p
  have hm (l m) := Filtration.Last.sum_weight Finset.univ atB atB_inj
    (fun i _ => S.backDark_last C a F c e i l m (S.state C a F p) hc hv)
  simp only [hm]
  have h2 (i : Fin q) :
      (∑ l, ∑ m, weight (S.backDark C a F c e l m (S.state C a F p) i)) ≤
      tagCost K*k*(‖fee K S.B‖^2*(H*k*load q k)) := by
    refine (Finset.sum_le_sum (fun l _ =>
      (S.normDark C a F c e i).free (S.uFree C a c e l (Finset.Iic i) (S.state C a F p)))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (S.free_u C a F c e (Finset.Iic i) p hc hb)
      (mul_nonneg (tagCost_nn K) (Nat.cast_nonneg _))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
  conv_lhs at ht => rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) ht
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem dark_total (h : S.Large) (hH : 1 ≤ H) (g : S.Sector C a true 1 H P Q) :
    (∑ l, ∑ m, weight (S.wFree C a F c e l m Finset.univ Finset.univ (S.state C a F p))) ≤
      (8 * ‖fee K S.B‖^2 * (H+1) * (tagCost K+1)) * (q*(k:ℝ)^2*load q k) := by
  have hf := S.front_weight C a F c e p hc h hH g
  have hb := S.back_weight C a F c e p hc (S.ordinary_bell C a h.size hH g)
  simp only [split_w]
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => weight_add_le _ _).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf hb) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h0 : 1 ≤ (q:ℝ)*k^2*load q k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h.size.slots (one_le_pow₀ h.size.base)) h.size.one
  have hg := tagCost_nn K
  have he := sq_nonneg ‖fee K S.B‖
  generalize ‖fee K S.B‖^2 = b at *
  generalize tagCost K = t at *
  generalize load q k = L at *
  nlinarith only [mul_nonneg he (sub_nonneg.mpr h0),
    mul_nonneg he (mul_nonneg (zero_le_one.trans hH) (zero_le_one.trans h0)),
    mul_nonneg he (mul_nonneg hg (zero_le_one.trans h0)),he]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
