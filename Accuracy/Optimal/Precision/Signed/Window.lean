import Accuracy.Optimal.Precision.Signed.Response
import Accuracy.Optimal.Precision.Signed.Offer
import Accuracy.Optimal.Precision.Window

/-! # Control of a selected A call across all adaptive histories -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] {m n : ℕ}
    (W : Window k K R m n) (S : Setting k K q R) (hm : m ≤ q) (hn : n ≤ q)
    (a : Tag K) (u v : Axes k)

abbrev value (η : ℝ) := W.memory (funds K R u v η)

omit [NeZero k] [NeZero K] in
theorem lower (hr : 0 < R) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    1 ≤ value W u v η :=
  W.epoch.value_lower fun D => (track K u v).lower D hr ha hb

include S hm hn in
theorem second (η : ℝ) :
    Iso.back W.runB (value W.advanceB u v η) =
      (1 : CMatrix (Env k K)) ⊗ₖ value W u v η :=
  W.epoch.close_eq _ (fun i => unaffected u v S _ (W.allowed hm hn i) η)

theorem vanish (F : Frames k K) (η : ℝ) (i j : Data k) (h : i.1 ≠ j.1) :
    Silent (boxA S.G S.O F) (Iso.back (W.runA S hm hn (some a))
      (u.unitOp i j ⊗ₖ value (W.advanceA S hm hn (some a)) u v η)) :=
  silent_A _ _ _ _ h (W.epoch.step_masked _ _ (funds K R u v η) _ _ _
    (fun x => S.cross_A _ (W.allowed hm hn x) (some a) u i j _))

def feeAt (γ η : ℝ) (i : W.epoch.hist) :=
  correction S (W.epoch.bank i) (W.allowed hm hn i) u v a γ η

theorem private_le {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) (γ : ℝ) :
    Iso.back (W.runA S hm hn (some a))
      (test u v γ ⊗ₖ value (W.advanceA S hm hn (some a)) u v η) ≤
        onHistory W.epoch (fun i => 1 + effective (K := K) (feeAt W S hm hn a u v γ η i))
          (funds K R u v η) := by
  rw [← history_raw]
  unfold value Window.memory Window.runA
  rw [Epoch.step_back]
  exact Iso.perm_mono _ (Sector.mono (fun i =>
    offers S _ (W.allowed hm hn i.2) u v ha hb a γ))

theorem first {X Y : Register} (P : Round (Device k K) X Y) (F : Frames k K) {γ : ℝ}
    (hg : 0 ≤ γ) (ha : 0 ≤ chargeRate k S.B γ) (hb : chargeRate k S.B γ ≤ 1/4) :
    let η := chargeRate k S.B γ
    Live.response (M := W.space) (Y := P.firstWire) (P.firstCall (boxA S.G S.O F))
      (Iso.back (W.runA S hm hn (some a))
        (test u v γ ⊗ₖ value (W.advanceA S hm hn (some a)) u v η)) ≤
      (1 + burn k S.B γ) • ((1 : CMatrix X) ⊗ₖ value W u v η) := by
  refine (Live.response_mono _ (private_le W S hm hn a u v ha hb γ)).trans ?_
  exact response_le W.epoch P _ (boxA_iso _ _ _)
    (fun i => zero_le_one.trans ((track K u v).lower _ S.positive ha hb))
    (fun i => physical S.G _ (S.ready _ (W.allowed hm hn i)) S.small F a u v hg)


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
