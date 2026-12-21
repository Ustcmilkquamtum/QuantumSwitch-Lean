import Accuracy.Optimal.Precision.Campaign

/-!
# The endpoint of the first differential form is the detected signal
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

open Moments Capture

variable {q R : ℕ}

namespace Recording

variable (P : Recording k K q) (d : P.live 0) (C : Circuit k K (2*q))

theorem endpoint_at (B : ℝ) (E : Register) (D : Marks k q (P.HistorySpace E))
    (hl : D.left = P.aMark B E)
    (u v : Fin k × Hidden k (P.HistorySpace E)) :
    MarkArray.endpoint D.single u v =
      P.singleTest E B (P.combine E u) (P.combine E v) := by
  simp only [MarkArray.endpoint,Marks.single,Marks.one,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.kroneckerMap_apply,columnUnit,unitEntry,Matrix.of_apply,ite_mul,mul_ite,mul_zero,mul_one,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [hl,singleTest,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,transfer_at,
    ← Finset.mul_sum]
  ring

theorem paid (B : ℝ) (D : Marks k q (P.HistorySpace C.env))
    (hl : D.left = P.aMark B C.env) (u v : Trace C × Pair k → ℂ) :
    overlap ((P.capture d C).close u)
      (MarkArray.endpoint D.single *ᵥ (P.capture d C).close v) =
    overlap (P.store d u) (P.singleTest C.env B *ᵥ P.store d v) := by
  refine Fintype.sum_equiv (P.combine C.env) _ _ fun i => ?_
  rw [capture_store]
  refine congrArg (_ * ·) (Fintype.sum_equiv (P.combine C.env) _ _ fun j => ?_)
  simp only [endpoint_at P B C.env D hl,capture_store]

end Recording

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K)

abbrev privateSpace := (S.campaign a).HistorySpace C.env

abbrev capture := (S.campaign a).capture (S.start a) C

theorem observed_signal (D : Marks k q (S.privateSpace C a))
    (hl : D.left = (S.campaign a).aMark S.B C.env) :
    (S.capture C a).observed S.G S.O a D = S.impact C a := by
  unfold Capture.observed Film.duet impact
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  simp only [Film.act_at,Capture.reference_at]
  exact (S.campaign a).paid (S.start a) C S.B D hl (S.oriented C (World.frames w) a 0)
    (S.oriented C (World.frames w) a 1)

theorem cost_contradiction {ε T : ℝ} (hc : Simulates C ε)
    (hp : 0 ≤ ε) (he : ε*T ≤ 1/524288)
    (D : Marks k q (S.privateSpace C a)) (mask : CMatrix (Hidden k (S.privateSpace C a)))
    (hl : D.left = (S.campaign a).aMark S.B C.env)
    (h : (S.capture C a).Costs S.G S.O a D mask T)
    (hO : S.O 0 = 1) : ‖S.impact C a‖ ≤ 1/4 := by
  rw [← observed_signal S C a D hl]
  exact h.small hO hc hp he

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
