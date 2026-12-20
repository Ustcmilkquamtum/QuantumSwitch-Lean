import Accuracy.Lower.Scaled
import Accuracy.Lower.Stopped

/-!
# Visible projections and the two ordered terms

Fixing the bra removes any antiholomorphic dependence in the probe.
The zero trace contraction holds for every tilt, and shifting both
marks to the bra exposes the small visible error on the ket.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Matrix QIT
open scoped ComplexConjugate

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S}

omit [DecidableEq S] in
private theorem differentiable_memory (A : S → Bool) (s : S) (R : Register)
    (r : Bit) (u v : Bit × R) :
    Differentiable ℂ (fun z => memory R (probe A z s) r u v) := by
  rcases u with ⟨i,u⟩
  rcases v with ⟨j,v⟩
  by_cases h : A s = true
  · simp only [memory, probe, h, ite_true, kroneckerMap_apply, tilt, Matrix.of_apply]
    by_cases hj : j = r <;> by_cases hi : i = r <;>
      simp [hj, hi]
  · have he (z : ℂ) : probe A z s = plain := by simp [probe, h]
    simp only [he]
    exact differentiable_const _

theorem Plan.differentiable_base {c : Tree X Y Ω} (t : Plan c) (A : S → Bool)
    (k : t.env) (x : X) (y : Y) :
    Differentiable ℂ (fun z => t.base (probe A z) k y x) := by
  induction t with
  | finish D U hu => exact differentiable_const _
  | query s hs R child ih =>
    rcases k with ⟨k,r⟩
    simp only [base, joinK, Matrix.mul_apply]
    exact Differentiable.fun_sum (fun i _ =>
      (ih k i y).mul (differentiable_memory A s R r i x))
  | branch M U hu child ih =>
    rcases k with ⟨i,k,r⟩
    simp only [base, joinK, Matrix.mul_apply]
    exact Differentiable.fun_sum (fun j _ => (ih i k j y).mul_const _)

variable {M N : ℕ} {ε : ℝ} {c : SwitchCircuit Qubit M N}

def power (M N : ℕ) : ℝ := Real.exp 3 * (M * (3 * (N : ℝ)))
def loss (M N : ℕ) (ε : ℝ) : ℝ := Real.sqrt (allowance ε) * Real.sqrt (power M N)

theorem loss_nonneg : 0 ≤ loss M N ε := by unfold loss; positivity

namespace Plan

def markedLine (t : Plan c) (p : Bit) (z : ℂ) (y : CT) :=
  line (t.twice (early p) false (probe (early p) z)) (p,1) y

def dualLine (t : Plan c) (p : Bit) :=
  line (t.twice (early p) true ground) (p,0) (p,0)

def response (t : Plan c) (p : Bit) (z : ℂ) :=
  overlap (t.dualLine p) (t.amp p 1 z (p,1))

theorem differentiable_response (t : Plan c) (p : Bit) :
    Differentiable ℂ (t.response p) := by
  unfold response overlap
  exact Differentiable.fun_sum (fun k _ =>
    (t.differentiable_base (early p) k (p,1) (p,1)).const_mul _)

theorem mark_power (t : Plan c) (p : Bit) (e : Bool) (x y : CT) (z : ℂ)
    (hz : gain z ^ number M N p ≤ Real.exp 3) :
    weight (line (t.twice (early p) e (probe (early p) z)) x y) ≤ power M N := by
  refine (t.twice_bound (early p) e z x y).trans ?_
  refine (mul_le_mul_of_nonneg_right hz (by positivity :
    (0 : ℝ) ≤ (names (other (early p : Slots M N → Bool)) Finset.univ).card *
      (3 * (number M N p : ℝ)))).trans ?_
  fin_cases p <;> simp [power, names_A, names_B]
  ring_nf
  exact le_rfl

theorem mark_zero_power (t : Plan c) (p : Bit) (e : Bool) (x y : CT) :
    weight (line (t.twice (early p) e ground) x y) ≤ power M N := by
  have he : gain 0 ^ number M N p ≤ Real.exp 3 := by
    simp [gain]
  simpa only [probe_zero] using t.mark_power p e x y 0 he

theorem dual_power (t : Plan c) (p : Bit) : weight (t.dualLine p) ≤ power M N :=
  t.mark_zero_power p true _ _

theorem move_marked (t : Plan c) (p q : Bit) (z : ℂ) :
    overlap (t.key p 0) (t.markedLine p z (p,q)) =
      overlap (t.dualLine p) (t.amp p 1 z (p,q)) := by
  have he := congrArg (fun F : MatrixMap CT CT =>
    F (Matrix.single (p,1) (p,0) 1) (p,q) (p,0))
    (t.move_twice (early p) false (probe (early p) z) ground)
  simp only [cross_single] at he
  exact he

theorem ordered_zero (t : Plan c) (p : Bit) (z : ℂ) :
    ∑ y : CT, overlap (line (t.base ground) (p,0) y) (t.markedLine p z y) = 0 := by
  have he := t.trace_twice (early p) false z (Matrix.single (p,1) (p,0) 1)
  simp only [Matrix.trace, Matrix.diag_apply, cross_single] at he
  exact he

private theorem one_term_bound {J : Type} [Fintype J] [DecidableEq J]
    (f : J → ℂ) {L : ℝ} (hL : 0 ≤ L) (i : J)
    (h : ∑ j, f j = 0) (hsmall : ∀ j, j ≠ i → ‖f j‖ ≤ L) :
    ‖f i‖ ≤ Fintype.card J * L := by
  have hz := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [h] at hz
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j hj =>
    hsmall j (Finset.mem_erase.mp hj).1)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hL

theorem matched_estimate (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p : Bit) {z : ℂ} (hz : gain z ^ number M N p ≤ Real.exp 3) :
    ‖overlap (t.dualLine p) (t.amp p 1 z (p,0))‖ ≤ 4 * loss M N ε := by
  rw [← move_marked]
  have he := one_term_bound
    (fun y : CT => overlap (line (t.base ground) (p,0) y) (t.markedLine p z y))
    (loss_nonneg (M := M) (N := N) (ε := ε)) (p,0) (t.ordered_zero p z)
    (fun y hy => overlap_le (t.wrong h hε p 0 y hy) (t.mark_power p false (p,1) y z hz))
  rw [show Fintype.card CT = 4 by decide, Nat.cast_ofNat] at he
  exact he

theorem circle_response (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p : Bit) (hm : 0 < number M N p) (z : ℂ) (hz : ‖z‖ = (Real.sqrt (number M N p))⁻¹) :
    ‖t.response p z‖ ≤ Real.sqrt (number M N p) * (5 * loss M N ε) := by
  have h₁ := t.matched_estimate h hε p (gain_on_circle _ hm hz)
  have h₂ := overlap_le (t.dual_power p) (t.amp_residual h hε p hm hz)
  rw [overlap_sub_right, overlap_smul_right, mul_comm (Real.sqrt (power M N))] at h₂
  have h₃ := norm_sub_le (overlap (t.dualLine p) (t.amp p 1 z (p,0)))
    (overlap (t.dualLine p) (t.amp p 1 z (p,0)) - z * t.response p z)
  rw [sub_sub_cancel, norm_mul, hz] at h₃
  have hm' : 0 < Real.sqrt (number M N p) := by positivity
  apply (inv_mul_le_iff₀ hm').mp
  unfold response loss at *
  linarith

theorem at_zero (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p : Bit) (hm : 0 < number M N p) :
    ‖overlap (t.dualLine p) (t.key p 1)‖ ≤ Real.sqrt (number M N p) * (5 * loss M N ε) := by
  have hr : 0 < (Real.sqrt (number M N p))⁻¹ := by positivity
  have he := disk_bound (t.differentiable_response p) hr (t.circle_response h hε p hm)
    (z := 0) (by simp)
  simpa only [response, amp_key] using he

end Plan
end QuantumSwitch.Accuracy.Lower
