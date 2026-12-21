import Accuracy.Optimal.Precision.Retain

/-!
# Finite history spaces at a moving cut

The separate A and B counters ensure that every pool has received
at most the number of corresponding physical calls, including
oversized histories having zero amplitude on a particular input.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 32768

variable {q R m n : ℕ}

structure Window (k K R m n : ℕ) where
  epoch : Epoch k K
  charged : ∀ i, (epoch.bank i).charge R m n

namespace Window

def empty (k K R : ℕ) : Window k K R 0 0 where
  epoch := ⟨Register.of Unit,fun _ => Bank.origin k K⟩
  charged _ := Bank.origin_charge k K R

variable (P : Window k K R m n)

abbrev space := P.epoch.state R
abbrev memory (V : BankValue k K R) : CMatrix P.space := P.epoch.value V

theorem allowed (hm : m ≤ q) (hn : n ≤ q) (i : P.epoch.hist) :
    (P.epoch.bank i).charge R q q :=
  ⟨fun j => ((P.charged i).1 j).trans hm,fun j => ((P.charged i).2 j).trans hn⟩

variable [NeZero k] [NeZero K] (S : Setting k K q R) (hm : m ≤ q) (hn : n ≤ q)

abbrev first (a : Option (Tag K)) : P.epoch.Flow R :=
  fun i => S.routeA (P.epoch.bank i) (P.allowed hm hn i) (picks a)

abbrev second : P.epoch.Flow R := fun i => Setting.routeB (P.epoch.bank i) R

abbrev advanceA (a : Option (Tag K)) : Window k K R (m+1) n where
  epoch := P.epoch.advance (P.first S hm hn a)
  charged j := Setting.nextA_charge _ (P.charged j.1.2) j.2.1

abbrev advanceB : Window k K R m (n+1) where
  epoch := (P.epoch.advance P.second).retain
  charged j := Setting.nextB_charge _ (P.charged j.2.1.2) j.2.2.1

def runA (a : Option (Tag K)) :
    ADevice k K P.space (P.advanceA S hm hn a).space :=
  P.epoch.step (P.first S hm hn a)

def runB : BDevice k K P.space P.advanceB.space :=
  P.epoch.close P.second

theorem runA_iso (a : Option (Tag K)) :
    (P.runA S hm hn a)ᴴ * P.runA S hm hn a = 1 :=
  P.epoch.step_iso _ (fun i => S.valid_A _ (P.allowed hm hn i) _)

include S hm hn in
theorem runB_iso : P.runBᴴ * P.runB = 1 :=
  P.epoch.close_iso _ (fun i => S.valid_B _ (P.allowed hm hn i))

theorem runA_emits (a : Option (Tag K)) :
    Compatible (P.runA S hm hn a) S.G :=
  P.epoch.step_emits _ _ (fun i => S.emits _ (P.allowed hm hn i) _)

def tilt (u : Axes k) (η : ℝ) : CMatrix P.space :=
  P.memory (fun D => (watch K u).value D R η)

omit [NeZero k] [NeZero K] in
theorem tilt_lower (u : Axes k) {η : ℝ} (hr : 0 < R) (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    1 ≤ P.tilt u η :=
  P.epoch.value_lower fun D => (watch K u).lower D hr ha hb

theorem runA_back (a : Option (Tag K)) (u : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    Iso.back (P.runA S hm hn a)
      ((1 + η • u.select) ⊗ₖ (P.advanceA S hm hn a).tilt u η) ≤
      (1 : CMatrix (Env k K)) ⊗ₖ P.tilt u η :=
  P.epoch.step_le _ (fun i => S.tilted_A _ (P.allowed hm hn i) u ha hb _)

include S hm hn in
theorem runB_back (u : Axes k) (η : ℝ) :
    Iso.back P.runB (P.advanceB.tilt u η) =
      (1 : CMatrix (Env k K)) ⊗ₖ P.tilt u η :=
  P.epoch.close_eq _ (fun i => S.unaffected_B _ (P.allowed hm hn i) u η)

theorem runA_cross (a : Option (Tag K)) (u : Axes k) (η : ℝ) (i j : Data k) :
    ∀ m n, ∃ D : CMatrix (Pair k),
      part (Iso.back (P.runA S hm hn a)
        (u.unitOp i j ⊗ₖ (P.advanceA S hm hn a).tilt u η)) m n =
      effective (S.G.Rᴴ * move i.1 j.1 D * S.G.R) :=
  P.epoch.step_masked _ _ (fun D => (watch K u).value D R η) _ _ _
    (fun x => S.cross_A _ (P.allowed hm hn x) a u i j _)

end Window

end QuantumSwitch.Accuracy.Optimal.Precision
