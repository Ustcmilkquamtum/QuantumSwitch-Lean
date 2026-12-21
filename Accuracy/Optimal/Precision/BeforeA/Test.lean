import Accuracy.Optimal.Precision.BeforeA.Separate

/-! # Completing to the full row leaves one same-slot charge -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared World
namespace FirstMark
open Setting

variable {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (c e : Bit)
  (p : Trial K) (hc : c ≠ e)

variable (s : Fin q)

def allAt (m : Pair k) := S.freeD C a F c e m Finset.univ (S.state C a F p)

include hc in
theorem charge :
    (∑ l, weight (S.frontA C a F c e (S.state C a F p) s l)) ≤
      ‖fee K S.B‖^2/k * (2*(testPair (S.panel C a true 1 s)
        (allAt S C a F c e p) + 2*k * (tagCost K*k))) := by
  let v := S.state C a F p
  let x := fun m => S.freeD C a F c e m (Finset.Iio s) v
  let z := fun m => S.deltaFirst C a F c e s m *ᵥ v
  have ht := Filtration.skip_pair (S.Aline_local C a F s 1) (S.Aline_nonneg C a s 1)
    (x := x) (y := allAt S C a F c e p) (m := z)
    (fun i => (past S C a F c e p hc s i).mono (Nat.le_succ _))
    (future S C a F c e p hc s)
  have hz : (∑ m, weight (z m)) ≤ tagCost K * k := by
    simpa only [z,v,state_mass,mul_one] using!
      (S.normFirst C a F c e s).free (S.state C a F p)
  refine (S.atomA_row C a c e s x).trans
    (mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity))
  rw [panel_A]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((S.panel_pair_small C a s true 1 z).trans
      (mul_le_mul_of_nonneg_left hz (by positivity)))) (by norm_num)

include hc in
theorem total {H : ℝ} {P Q : CMatrix (Tape k q)} (hH : 1 ≤ H)
    (h : S.Large) (g : S.Sector C a true 1 H P Q) :
    (∑ s, ∑ l, weight (S.frontA C a F c e (S.state C a F p) s l)) ≤
      ‖fee K S.B‖^2/k * (2*(2*(H*k*load q k * (4*(q*(tagCost K*k)))+1) +
        q*(2*k * (tagCost K*k)))) := by
  have hn : ∀ m, Rare q 60 (S.takeTape C a true P) (allAt S C a F c e p m) :=
    fun m => S.rare_freeD C a F c e m p Finset.univ g h hc
  have hb := S.pair_budget C a g h.size hH Finset.univ (by decide : 4 ≤ 60) hn
  have hu := S.free_diff C a F c e Finset.univ p hc h
  have hL := h.size.pos_load
  refine (Finset.sum_le_sum fun s _ => charge S C a F c e p hc s).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) (by norm_num))) (le_of_eq (by ring))


end FirstMark

end QuantumSwitch.Accuracy.Optimal.Precision
