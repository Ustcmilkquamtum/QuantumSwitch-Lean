import Accuracy.Optimal.Shared.Good.Route
import Accuracy.Optimal.Shared.Good.Display
import Accuracy.Optimal.Shared.Good.Write

/-! # A matrix inequality at every private cut of the double recording -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (a : Fin q → Option (Tag K))
  {v : Fin k → ℂ} (hv : weight v = 1)
  {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)

def live (t : Fin (q+1)) : CMatrix ((S.double a).live t) :=
  (S.opened a t).memory (value K R v hv η)

def mid (s : Fin q) : CMatrix ((S.double a).mid s) :=
  (S.openedMid a s).memory (value K R v hv η)

include ha hb

theorem live_lower (t : Fin (q+1)) : 1 ≤ live S a hv (η:=η) t :=
  (S.opened a t).epoch.value_lower fun D => (allPools K v hv).lower D S.positive ha hb

theorem step_A {b : Bit} {A : CMatrix (Release k)} (hA : A ≤ test b v η) (s : Fin q) :
    Iso.back ((S.double a).A s) (A ⊗ₖ mid S a hv (η:=η) s) ≤
      (1 : CMatrix (Env k K)) ⊗ₖ live S a hv (η:=η) s.castSucc := by
  have hl : 1 ≤ mid S a hv (η:=η) s :=
    (S.openedMid a s).epoch.value_lower fun D => (allPools K v hv).lower D S.positive ha hb
  apply (Iso.back_mono _ (Iso.right_mono hA (zero_le_one.trans hl))).trans
  let W := S.opened a s.castSucc
  exact W.epoch.step_le (W.first S s.isLt.le s.isLt.le (a s))
    (U := test b v η) (V := value K R v hv η)
    (fun i => route_A S _ (W.allowed s.isLt.le s.isLt.le i) hv ha hb b _)

theorem step_B {B : CMatrix (Release k)} (hB : B ≤ test 1 v η) (s : Fin q) :
    Iso.back ((S.double a).B s) (B ⊗ₖ live S a hv (η:=η) s.succ) ≤
      (1 : CMatrix (Env k K)) ⊗ₖ mid S a hv (η:=η) s := by
  apply (Iso.back_mono _ (Iso.right_mono hB
    (zero_le_one.trans (live_lower S a hv ha hb s.succ)))).trans
  let W := S.openedMid a s
  exact W.epoch.step_le W.second (U := test 1 v η) (V := value K R v hv η)
    (fun i => route_B S _ (W.allowed s.isLt s.isLt.le i) hv ha hb)

theorem initial :
    (live S a hv (η:=η) 0 (S.double a).start (S.double a).start).re ≤
      Real.exp (Fintype.card (Key K) * (6*η*R)) := by
  have hs := (allPools K v hv).start_entry S.positive ha hb
    (Classical.choice (Bank.start k K R))
  change (Matrix.blockDiagonal' (fun _ : Unit => (allPools K v hv).value
    (Bank.origin k K) R η) ⟨(),Classical.choice (Bank.start k K R)⟩
      ⟨(),Classical.choice (Bank.start k K R)⟩).re ≤ _
  rw [Matrix.blockDiagonal'_apply_eq]
  exact hs

theorem recorded {b : Bit} {A B : CMatrix (Release k)} (hA : A ≤ test b v η)
    (hB : B ≤ test 1 v η) (hA' : 0 ≤ A) (hB' : 0 ≤ B) :
    Ledger (S.protocol a) A
      (fun t => past ((S.identify a).live t) (power t.val B) (live S a hv (η:=η) t))
      (fun s => past ((S.identify a).mid s) (power s.val B) (mid S a hv (η:=η) s)) :=
  ⟨hA',fun s => past_A (S.identify a) s hB' (step_A S a hv ha hb hA s),
    fun s => past_B (S.identify a) s hB' (step_B S a hv ha hb hB s)⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Good
