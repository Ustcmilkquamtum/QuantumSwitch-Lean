import Accuracy.Optimal.Moments.Discount
import Accuracy.Optimal.Moments.Weights
import Accuracy.Optimal.Moments.OuterCost

/-! # The weighted one-query inequality in coefficient coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Slot

variable (S : Slot k X Y) (u : Axes k) (C : Couple k H)

def screen : CMatrix S.Front := u.markProj S.Wire

def enter (v : X × H → ℂ) := spect H S.pre *ᵥ v
def selected (v : X × H → ℂ) := spect H (S.screen u) *ᵥ S.enter v

set_option synthInstance.maxSize 1024

def paid (s : ℝ) (v : X × H → ℂ) :=
  strengthChange (spect H (S.screen u)) (-s/2) *ᵥ S.enter v

omit [Fintype H] in
theorem screen_adj : (spect H (S.screen u))ᴴ = spect H (S.screen u) := by
  rw [spect_dag,screen,u.mark_adj]

theorem screen_sq : spect H (S.screen u) * spect H (S.screen u) = spect H (S.screen u) := by
  rw [← spect_mul (X := S.FrontReg) (Y := S.FrontReg) (Z := S.FrontReg),screen,u.mark_sq]

theorem screen_next (c e : Bit) (z : ℂ) :
    Commute (spect H (S.screen u)) (S.nextOp u C c e z) := by
  refine (show Commute (spect H (S.screen u)) (liftOp S.FrontReg (C.balanced c e z))
    from spect_move (X := S.FrontReg) (Y := S.FrontReg) _ _).add_right ?_
  apply Commute.add_right
  · exact both_comm (S.crossD_comm u C c e) (S.crossD_comm u C e c) z
  exact (((S.crossC_supported u C c e).both (S.crossC_supported u C e c) z).add
    ((S.localTerm_supported u c e).both (S.localTerm_supported u e c) z)).comm

namespace Stage

variable {S u C} {L A D r : ℝ} {z : ℂ} {c e : Bit} [NeZero k]
  (hl : 1 ≤ ℓ) (sc : Scale k m L ℓ A D r z)

include sc in
theorem pay (hm : 0 < m) (hne : c ≠ e) (hL : S.Isometric) (h : S.Local A r)
    (v : X × H → ℂ)
    (hv : Prepared (C.alphabet hl) (C.balanced c e z) v k m D (reserve (C.balanced c e z) v m k))
    (hq : Prepared (X := S.FrontReg) (C.alphabet hl) (C.balanced c e z) (S.selected u v) k m D
      (reserve (X := S.FrontReg) (C.balanced c e z) (S.selected u v) m k)) :
    balanceValue (S.nextOp u C c e z) m (S.paid u (stepWidth k m L) v) ≤
      (1+6*((m:ℝ)/(k^2*L))) * balanceValue (liftOp X (C.balanced c e z)) m v := by
  have ha := zero_le_one.trans sc.large
  have hp := zero_lt_one.trans_le sc.budget
  have hd := sc.loss_spec
  have ht := (S.update u C hl ha hL h hne z).step hv hq hd.1 hd.2.1
    (sc.rate_small.trans (by norm_num)) (by omega) le_rfl
  have he : weight (S.enter v) = weight v := by
    simpa only [pow_zero,energy_one,enter] using! spect_energy (Y := S.FrontReg) (C.balanced c e z) S.pre hL.1 v 0
  have hf : 0 ≤ energy (liftOp S.FrontReg (C.balanced c e z) ^ (m+m)) (S.selected u v) := by
    rw [even_energy (by rw [lift_adj,C.balanced_adj])]
    exact weight_nonneg _
  rw [balanceValue,paid,discount_energy _ _ (S.screen_adj u) (S.screen_sq u)
      ((S.screen_next u C c e z).pow_right _),
    discount_weight _ _ (S.screen_adj u) (S.screen_sq u),he]
  apply normalize_cost (by positivity) hd.1 (weight_nonneg (S.selected u v)) hf
    (pow_le_one₀ (Real.exp_pos (-(k:ℝ))).le (Real.exp_le_one_iff.mpr (by simp)))
    (discounted_error sc.budget hd.2.2.2) sc.outside sc.inside
    (scale_reserve (C.balanced_adj _ _ _) v m k)
    (scale_reserve (X := S.FrontReg) (C.balanced_adj _ _ _) (S.selected u v) m k)
  exact ht

end Stage
end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
