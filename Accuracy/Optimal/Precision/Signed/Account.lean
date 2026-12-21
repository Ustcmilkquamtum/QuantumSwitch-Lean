import Accuracy.Optimal.Precision.Signed.Window
import Accuracy.Optimal.Precision.Signed.Induct
import Accuracy.Optimal.Precision.FieldA

/-! # The actual circuit realizes the two-direction account -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] {C : Circuit k K (2*q)}
    (S : Setting k K q R) (a : Tag K) (M : Experiment C) (F : Frames k K) (p : Trial K)

abbrev bankAt (t : Fin (q+1)) (u v : Axes k) (η : ℝ) :=
  value (S.timeline (Setting.select q a) t) u v η

def reserve (K R : ℕ) (η : ℝ) := (Fintype.card (Key K):ℝ) * (6*η*R)

theorem initial (u v : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    (bankAt S a 0 u v η (S.start a) (S.start a)).re ≤ Real.exp (reserve K R η) := by
  have hs := (track K u v).start_entry S.positive ha hb (Classical.choice (Bank.start k K R))
  change (Matrix.blockDiagonal' (fun _ : Unit => (track K u v).value (Bank.origin k K) R η)
    ⟨(),Classical.choice (Bank.start k K R)⟩ ⟨(),Classical.choice (Bank.start k K R)⟩).re ≤ _
  rw [Matrix.blockDiagonal'_apply_eq]
  exact hs

abbrev process :=
  (S.campaign a).chain M.deck S.G S.O F (M.start (S.campaign a) (S.start a) p)

def balance (u v : Axes k) (η : ℝ) (t : Fin (q+1)) :=
  (1 : CMatrix (M.deck.live t)) ⊗ₖ bankAt S a t u v η

theorem origin (u v : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    Moments.energy (balance S a M u v η 0) (process S a M F p).start ≤ Real.exp (reserve K R η) := by
  have hs := (S.campaign a).start_value (S.start a) M.deck (M.deck.first *ᵥ input k p)
    (bankAt S a 0 u v η)
  have hw : weight (M.deck.first *ᵥ input k p) = 1 :=
    (iso_weight M.deck.first_iso _).trans (initial_weight _ _ _)
  rw [overlap_self,hw,Complex.ofReal_one,one_mul] at hs
  exact (congrArg Complex.re hs).le.trans (initial S a u v ha hb)

theorem round (u v : Axes k) {γ : ℝ} (hg : 0 ≤ γ)
    (ha : 0 ≤ chargeRate k S.B γ) (hb : chargeRate k S.B γ ≤ 1/4) (s : Fin q) (U : Basis k) :
    let η := chargeRate k S.B γ
    (process S a M F p).back s U (test u v γ) (balance S a M u v η s.succ) ≤
      (1 + burn k S.B γ) • balance S a M u v η s.castSucc := by
  let η := chargeRate k S.B γ
  have hs := second (S.middle (Setting.select q a) s) S s.isLt s.isLt.le u v η
  exact ((M.deck.gate s).interaction_back (boxA S.G S.O {F with VA := U}) (boxB_iso F)
    ((S.campaign a).A s) hs (test u v γ)).le.trans
      (first (S.timeline (Setting.select q a) s.castSucc) S s.isLt.le s.isLt.le a u v (M.deck.gate s)
        {F with VA := U} hg ha hb)

def circuit (U : Basis k) (u v : Axes k) {γ : ℝ} (hg : 0 ≤ γ)
    (ha : 0 ≤ chargeRate k S.B γ) (hb : chargeRate k S.B γ ≤ 1/4) :
    Account (process S a M F p) U u v γ (reserve K R (chargeRate k S.B γ)) (burn k S.B γ) where
  balance := balance S a M u v (chargeRate k S.B γ)
  lower i := Iso.extra_lower (lower (S.timeline (Setting.select q a) i) u v S.positive ha hb)
  start := origin S a M F p u v ha hb
  step s := round S a M F p u v hg ha hb s U
  cross s i j hij := (M.deck.gate s).interaction_zero (boxB_iso F)
    (vanish (S.timeline (Setting.select q a) s.castSucc) S s.isLt.le s.isLt.le a u v
      {F with VA := U} (chargeRate k S.B γ) i j hij)
    (second (S.middle (Setting.select q a) s) S s.isLt s.isLt.le u v (chargeRate k S.B γ))


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
