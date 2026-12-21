import Accuracy.Optimal.Precision.ReferenceWave

/-!
# Sufficient estimates for one physical experiment

All quantities use the same private archive and the same public frames.
The AB derivative is projected only after the sum has been formed.
The BA derivative is left unprojected.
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

open World Film Target

namespace Capture

variable {X : Type} [Fintype X] [DecidableEq X] [NeZero k] [NeZero K]
  {n q : ℕ} {C : Circuit k K n} (S : Capture C X)
  (G : Geometry k) (O : Angles k K) (a : Tag K)
  (D : Marks k q X) (mask : CMatrix (Hidden k X))

def actionAB (c d : Bit) :=
  (S.run G O a 0 d).ab c d D.single D.ordered

def actionBA (c d : Bit) :=
  (S.run G O a 1 d).ba c d G O D.reverse

structure Costs (T : ℝ) : Prop where
  separate : D.Independent
  hermitian : maskᴴ = mask
  ordinary : ∀ c, latent mask (S.run G O a 0 c).field = (S.run G O a 0 c).field
  vanish : (S.run G O a 0 0).field.duet (S.actionAB G O a D 0 1) = 0
  remainder : ‖(S.run G O a 1 0).field.duet (S.actionBA G O a D 0 1)‖ ≤ 1/32
  forwardAB : (latent mask (S.actionAB G O a D 0 1)).mass ≤ T
  backwardAB : (latent mask (S.actionAB G O a D.flip 1 0)).mass ≤ T
  forwardBA : (S.actionBA G O a D 0 1).mass ≤ T
  backwardBA : (S.actionBA G O a D.flip 1 0).mass ≤ T
  topRow : (act (MarkArray.endpoint D.single) (S.readTop G O a 1)).mass ≤ T
  refRow : (act (MarkArray.endpoint D.flip.single) (S.reference G O a 0)).mass ≤ T
  sideRow : (act (MarkArray.endpoint D.flip.ordered) (S.readSide G O a 0)).mass ≤ T
  backRow : (act (MarkArray.endpoint D.reverse) (S.readBack G O a 1)).mass ≤ T

def onTop :=
  Wave.reward (S.run G O a 0 0) (S.run G O a 0 1) 0 1 D.single (top a)

def onSide :=
  Wave.reward (S.run G O a 0 0) (S.run G O a 0 1) 0 1 D.ordered (side a)

def onBack :=
  Wave.reward (S.run G O a 1 0) (S.run G O a 1 1) 0 1 D.reverse (back a)

variable {S G O a D mask} {T ε : ℝ}

namespace Costs

theorem front (h : S.Costs G O a D mask T) (hc : Simulates C ε) (he : ε*T ≤ 1/524288) :
    ‖S.onTop G O a D - S.onSide G O a D‖ ≤ 1/64 := by
  apply Wave.bound_ab _ _ _ _ _ mask h.hermitian he
  · exact S.residual G O a 0 0 hc
  · exact S.residual G O a 0 1 hc
  · exact h.ordinary 0
  · exact h.ordinary 1
  · exact h.vanish
  · exact h.forwardAB
  · rw [D.single_dual,D.ordered_dual h.separate]
    exact h.backwardAB

theorem rear (h : S.Costs G O a D mask T) (hc : Simulates C ε) (he : ε*T ≤ 1/524288) :
    ‖S.onBack G O a D‖ ≤ 1/16 := by
  apply Wave.bound_ba _ _ _ G O _ he
  · exact S.residual G O a 1 0 hc
  · exact S.residual G O a 1 1 hc
  · exact h.remainder
  · exact h.forwardBA
  · rw [D.reverse_dual h.separate]
    exact h.backwardBA

theorem tagged (h : S.Costs G O a D mask T) (hO : O 0 = 1)
    (hc : Simulates C ε) (hp : 0 ≤ ε) (he : ε*T ≤ 1/524288) :
    ‖S.observed G O a D - S.onTop G O a D‖ ≤ 1/64 := by
  apply small_difference _ he (S.tag_error G O a 0 hO hc hp) (S.tag_error G O a 1 hO hc hp)
    h.topRow
  rw [← MarkArray.dual_endpoint,D.single_dual]
  exact h.refRow

theorem switched (h : S.Costs G O a D mask T)
    (hc : Simulates C ε) (hp : 0 ≤ ε) (he : ε*T ≤ 1/524288) :
    ‖S.onSide G O a D - (2:ℂ)⁻¹ * S.onBack G O a D‖ ≤ 1/64 := by
  have ht := D.exchange_reward (S.readBack G O a 0) (S.readBack G O a 1)
  change _ = (2:ℂ)⁻¹ * S.onBack G O a D at ht
  rw [← ht]
  apply small_difference (MarkArray.endpoint D.ordered) he
    (S.strips_control G O a 0 hc hp) (S.strips_control G O a 1 hc hp)
    ((D.exchange_row _).trans h.backRow)
  rw [← MarkArray.dual_endpoint,D.ordered_dual h.separate]
  exact h.sideRow

theorem small (h : S.Costs G O a D mask T) (hO : O 0 = 1)
    (hc : Simulates C ε) (hp : 0 ≤ ε) (he : ε*T ≤ 1/524288) :
    ‖S.observed G O a D‖ ≤ 1/4 := by
  have step (z w : ℂ) : ‖z‖ ≤ ‖z-w‖ + ‖w‖ := by
    exact (show ‖z‖ = ‖(z-w)+w‖ by simp).le.trans (norm_add_le _ _)
  refine (step _ (S.onTop G O a D)).trans ((add_le_add (h.tagged hO hc hp he)
    ((step _ (S.onSide G O a D)).trans ((add_le_add (h.front hc he)
      ((step _ ((2:ℂ)⁻¹ * S.onBack G O a D)).trans
        (add_le_add (h.switched hc hp he) le_rfl)))))).trans ?_)
  rw [norm_mul,norm_inv,Complex.norm_ofNat]
  linarith [h.rear hc he]

end Costs
end Capture

end QuantumSwitch.Accuracy.Optimal.Precision
