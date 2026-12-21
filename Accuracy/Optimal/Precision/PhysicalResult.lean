import Accuracy.Optimal.Precision.PhysicalCosts
import Accuracy.Optimal.Precision.BAPrice
import Accuracy.Optimal.Precision.OrderedEstimate
import Accuracy.Optimal.Precision.Program.Result
import Accuracy.Optimal.Precision.TailResult

/-!
# Physical comparison, with one set of marks and one common projection

All continuous and discrete estimates here refer to the same captured
circuit. The only change for the conjugate row is the flip of its marks.
-/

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

set_option maxHeartbeats 2000000 in
theorem physical_costs (K : ℕ) [NeZero K] (B : ℝ) : PhysicalCosts K B := by
  intro H D R J W U G E L M N Y hH hD hR hJ hW hU hG _hE hL hM hN hY
  let T := orderPrice (‖fee K B‖^2) H D W U
  let A₀ := compareAB G (2*J*W) (earlyPrice D (‖fee K B‖^2) H (tagCost K) W)
    (tagCost K*T)
  let A₁ := compareBA (D*testPrice H U L M N Y) (tagCost K*T)
    (R*tagCost K*‖fee K B‖^2)
  let A := max 1 (max (max A₀ A₁) (max E T))
  refine ⟨A,le_max_left _ _,?_⟩
  intro k q r _ S hB h hk C a P Q V F g f d j j' w u program head link front back insert
  have ht : S.OrderedBounds C a T := by
    dsimp only [T]
    rw [← hB]
    exact S.ordered_bounds C a h hH hD hW hU f d w u
  have hT : 0 ≤ T := orderPrice_pos (sq_nonneg _) hH hD hW hU
  have tail := S.tail_rows C a h.size hT ht
  have hs : 0 ≤ scale k q := by
    have := h.size.pos_load
    unfold scale
    positivity
  have h₀ : A₀ * scale k q ≤ A * scale k q := by
    exact mul_le_mul_of_nonneg_right
      ((le_max_left _ A₁).trans ((le_max_left _ _).trans (le_max_right _ _))) hs
  have h₁ : A₁ * scale k q ≤ A * scale k q := by
    exact mul_le_mul_of_nonneg_right
      ((le_max_right A₀ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hs
  have he : E * scale k q ≤ A * scale k q :=
    mul_le_mul_of_nonneg_right
      ((le_max_left _ T).trans ((le_max_right _ _).trans (le_max_right _ _))) hs
  have ha : T * scale k q ≤ A * scale k q :=
    mul_le_mul_of_nonneg_right
      ((le_max_right E _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs
  have ab (p : Trial K) (c e : Bit) (hc : c ≠ e) :
      (Target.latent (S.mask C a)
        ((S.packet C a p).ab c e (S.paid C a c e).single (S.paid C a c e).ordered)).mass ≤
        A * scale k q := by
    have hp := CostsAtMost.of_integral (S.program_integrable C a p c e hc) (program p c e hc)
    apply le_trans _ h₀
    have ht' := S.ab_cost C a c e p hc h hD hH hW hJ hG d g f w ht j' hp
    rw [hB] at ht'
    exact ht'
  have ba (p : Trial K) (c e : Bit) (hc : c ≠ e) :
      ((S.packet C a p).ba c e S.G S.O (S.paid C a c e).reverse).mass ≤ A * scale k q := by
    apply le_trans _ h₁
    have ht' := S.ba_cost C a c e p hc h hM hN hY hU hL hH hD hR front back insert
      u link f d ht j
    rw [hB] at ht'
    exact ht'
  have hf : (S.paid C a 0 1).flip = S.paid C a 1 0 := (S.staged C a).marks_flip _ _ _ _
  refine ⟨(S.staged C a).marks_independent (S.remembered C a) S.B 0 1, S.mask_adj C a,
    fun c => S.fixes_field C a (a,0,c), S.full_zero C a,
    S.full_remainder C a h.size.load h.allowed hk,
    ab (a,0,1) 0 1 (by decide), ?_, ba (a,1,1) 0 1 (by decide), ?_,
    head.topRow.trans he, head.refRow.trans he, tail.sideRow.trans ha, tail.backRow.trans ha⟩
  · rw [hf]
    exact ab (a,0,0) 1 0 (by decide)
  · rw [hf]
    exact ba (a,1,0) 1 0 (by decide)

end QuantumSwitch.Accuracy.Optimal.Precision
