import Accuracy.Optimal.Precision.Window
import Accuracy.Optimal.Precision.Steering

/-!
# A complete adaptive private protocol

The choice function determines which primary A tests are isolated.
All other branches, B tests and history data are kept in the final
external memory. Its circuit-level potential is now available at
every cut, uniformly in the visible Haar frames.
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

variable [NeZero k] [NeZero K] {q R : ℕ}

namespace Setting

variable (S : Setting k K q R) (a : Fin q → Option (Tag K))

def timeline : (t : Fin (q+1)) → Window k K R t.val t.val :=
  Fin.induction (motive := fun t => Window k K R t.val t.val)
    (Window.empty _ _ _) (fun s P =>
      (P.advanceA S s.isLt.le s.isLt.le (a s)).advanceB)

abbrev middle (s : Fin q) : Window k K R (s.val+1) s.val :=
  (S.timeline a s.castSucc).advanceA S s.isLt.le s.isLt.le (a s)

theorem transition (s : Fin q) : S.timeline a s.succ = (S.middle a s).advanceB := by
  rfl

def protocol : Recording k K q where
  live t := (S.timeline a t).space
  mid s := (S.middle a s).space
  A s := (S.timeline a s.castSucc).runA S s.isLt.le s.isLt.le (a s)
  B s := (S.middle a s).runB
  isoA s := (S.timeline a s.castSucc).runA_iso S s.isLt.le s.isLt.le (a s)
  isoB s := (S.middle a s).runB_iso S s.isLt s.isLt.le

theorem protocol_valid : (S.protocol a).valid S.G :=
  fun s => (S.timeline a s.castSucc).runA_emits S s.isLt.le s.isLt.le (a s)

def init : (S.protocol a).live 0 :=
  ⟨(),Classical.choice (Bank.start k K R)⟩

theorem start_tilt (u : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ((S.timeline a 0).tilt u η (S.init a) (S.init a)).re ≤
      Real.exp (Fintype.card (Key K) * (6*η*R)) := by
  have hs := (watch K u).start_entry S.positive ha hb (Classical.choice (Bank.start k K R))
  change (Matrix.blockDiagonal' (fun _ : Unit => (watch K u).value (Bank.origin k K) R η)
    ⟨(),Classical.choice (Bank.start k K R)⟩ ⟨(),Classical.choice (Bank.start k K R)⟩).re ≤ _
  rw [Matrix.blockDiagonal'_apply_eq]
  exact hs

theorem budget_valid {A : ℝ} (ha : 4 ≤ A)
    (hb : Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k) :
    (S.protocol a).HasBudget S.G (S.init a) A := by
  intro u η hη hη'
  have hs : η ≤ 1/4 := hη'.trans (one_div_le_one_div_of_le (by norm_num) ha)
  refine ⟨{ value := fun t => (S.timeline a t).tilt u η
            mid := fun s => (S.middle a s).tilt u η
            lower := fun t => (S.timeline a t).tilt_lower u S.positive hη.le hs
            start := ?_
            test := fun s =>
              (S.timeline a s.castSucc).runA_back S s.isLt.le s.isLt.le (a s) u hη.le hs
            pass := fun s => (S.middle a s).runB_back S s.isLt s.isLt.le u η
            cross := fun s i j _ => (S.timeline a s.castSucc).runA_cross S s.isLt.le
               s.isLt.le (a s) u η i j }⟩
  refine (S.start_tilt a u hη.le hs).trans (Real.exp_le_exp.mpr ?_)
  exact (show (Fintype.card (Key K) : ℝ) * (6*η*R) =
    Fintype.card (Key K) * (6 * (R : ℝ)) * η by ring).le.trans
      (mul_le_mul_of_nonneg_right hb hη.le)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
