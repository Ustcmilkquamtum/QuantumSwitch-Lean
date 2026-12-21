import Accuracy.Optimal.Directional.Prefix
import Accuracy.Optimal.Precision.Signed.Account

/-!
# Physical realization on arbitrary input

The ordered isometries of a deck include every accessible memory and
reference. The initial vector may be any unit vector on that space.
The retirement memories alone start in their prescribed state.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Double

variable {X Y E : Register} {R : ℕ} [NeZero k] [NeZero K]
    (S : Setting k K q R) (a : Tag K) (P : Deck (Device k K) X Y E q)
    (F : Frames k K) (r : P.live 0 → ℂ)

abbrev procedure : Chain k q :=
  (S.campaign a).chain P S.G S.O F ((S.campaign a).start P (S.start a) r)

abbrev prefixVector (U : Basis k) (i : Fin (q+1)) :=
  (procedure S a P F r).state U i

theorem procedure_normalized (hr : weight r = 1) :
    weight (procedure S a P F r).start = 1 := by
  change weight ((S.campaign a).start P (S.start a) r) = 1
  rw [weight_prod_right]
  simpa [Recording.start,Matrix.one_apply,weight,mul_ite,apply_ite (‖·‖),
    ite_pow,Finset.sum_ite_irrel] using hr

def procedure_split : (procedure S a P F r).Split :=
  (S.campaign a).split P S.G S.O F _

def balance (u v : Axes k) (η : ℝ) (i : Fin (q+1)) :=
  (1 : CMatrix (P.live i)) ⊗ₖ bankAt S a i u v η

theorem origin (hr : weight r = 1) (u v : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    energy (balance S a P u v η 0) (procedure S a P F r).start ≤ Real.exp (reserve K R η) := by
  have hs := (S.campaign a).start_value (S.start a) P r (bankAt S a 0 u v η)
  rw [overlap_self,hr,Complex.ofReal_one,one_mul] at hs
  exact (congrArg Complex.re hs).le.trans (initial S a u v ha hb)

theorem step_bound (u v : Axes k) {γ : ℝ} (hg : 0 ≤ γ)
    (ha : 0 ≤ chargeRate k S.B γ) (hb : chargeRate k S.B γ ≤ 1/4) (s : Fin q) (U : Basis k) :
    let η := chargeRate k S.B γ
    (procedure S a P F r).back s U (Double.test u v γ) (balance S a P u v η s.succ) ≤
      (1 + burn k S.B γ) • balance S a P u v η s.castSucc := by
  let η := chargeRate k S.B γ
  have hs := second (S.middle (Setting.select q a) s) S s.isLt s.isLt.le u v η
  exact ((P.gate s).interaction_back (boxA S.G S.O {F with VA := U}) (boxB_iso F)
    ((S.campaign a).A s) hs (Double.test u v γ)).le.trans
      (first (S.timeline (Setting.select q a) s.castSucc) S s.isLt.le s.isLt.le a u v (P.gate s)
        {F with VA := U} hg ha hb)

def account (hr : weight r = 1) (U : Basis k) (u v : Axes k) {γ : ℝ} (hg : 0 ≤ γ)
    (ha : 0 ≤ chargeRate k S.B γ) (hb : chargeRate k S.B γ ≤ 1/4) :
    Account (procedure S a P F r) U u v γ (reserve K R (chargeRate k S.B γ)) (burn k S.B γ) where
  balance := balance S a P u v (chargeRate k S.B γ)
  lower i := Iso.extra_lower (lower (S.timeline (Setting.select q a) i) u v S.positive ha hb)
  start := origin S a P F r hr u v ha hb
  step s := step_bound S a P F r u v hg ha hb s U
  cross s i j hij := (P.gate s).interaction_zero (boxB_iso F)
    (vanish (S.timeline (Setting.select q a) s.castSucc) S s.isLt.le s.isLt.le a u v
      {F with VA := U} (chargeRate k S.B γ) i j hij)
    (second (S.middle (Setting.select q a) s) S s.isLt s.isLt.le u v (chargeRate k S.B γ))

end QuantumSwitch.Accuracy.Optimal.Directional
