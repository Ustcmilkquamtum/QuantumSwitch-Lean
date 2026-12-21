import Accuracy.Optimal.Precision.Regression
import Accuracy.Optimal.Precision.Backward

/-!
# The ordinary history does not depend on which tests were selected

The history comparison is on every pair of undilated environment words.
A terminal bank probe may depend on all the surviving pool data, including
the actual directions retired in earlier calls.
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
open Moments Recording Pipe

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)
  (a : Fin q → Option (Tag K))

def expect (t : Fin (q+1)) (U : Probes k q) (V : BankValue k K R)
    (h g : History k K q) : ℂ :=
  (S.protocol a).inspect t (cut U t) ((S.timeline a t).memory V)
    (cut h t) (cut g t) (S.init a) (S.init a)

def evaluateAt (b : Option (Tag K)) (U : CMatrix (Release k)) (V : BankValue k K R)
    (x y : PairEnv k K) : BankValue k K R :=
  pay (S.invoiceA b U (pay (invoiceB V) x.2 y.2)) x.1 y.1

theorem first_step (s : Fin q) (U : CMatrix (Release k)) (V : BankValue k K R)
    (x y : PairEnv k K) :
    (S.protocol a).retractAt s U ((S.timeline a s.succ).memory V) x y =
      (S.timeline a s.castSucc).memory (S.evaluateAt (a s) U V x y) := by
  change port (Iso.back ((S.timeline a s.castSucc).runA S s.isLt.le s.isLt.le (a s))
    (U ⊗ₖ port (Iso.back (S.middle a s).runB
      ((S.middle a s).advanceB.memory V)) x.2 y.2)) x.1 y.1 = _
  rw [Window.port_B,Window.port_A]
  rfl

theorem expect_succ (s : Fin q) (U : Probes k q) (V : BankValue k K R) (h g : History k K q) :
    S.expect a s.succ U V h g =
      S.expect a s.castSucc U (S.evaluateAt (a s) (U s) V (h s) (g s)) h g := by
  unfold expect
  erw [inspect_succ,cut_drop,cut_drop,cut_drop,cut_new,cut_new,cut_new,first_step]

theorem expect_zero (U : Probes k q) (V : BankValue k K R) (h g : History k K q) :
    S.expect a 0 U V h g =
      V (Bank.origin k K) (Classical.choice (Bank.start k K R))
        (Classical.choice (Bank.start k K R)) := by
  unfold expect
  erw [inspect_zero]
  change (Matrix.blockDiagonal' (fun _ : Unit => V (Bank.origin k K))
    ⟨(),Classical.choice (Bank.start k K R)⟩ ⟨(),Classical.choice (Bank.start k K R)⟩) = _
  rw [Matrix.blockDiagonal'_apply_eq]

theorem expect_irrel (b : Fin q → Option (Tag K)) (t : Fin (q+1))
    (V : BankValue k K R) (h g : History k K q) :
    S.expect a t (fun _ => 1) V h g = S.expect b t (fun _ => 1) V h g := by
  induction t using Fin.induction generalizing V with
  | zero => rw [expect_zero,expect_zero]
  | succ s ih =>
    rw [expect_succ,expect_succ,ih]
    simp only [evaluateAt,invoiceA_irrel S (a s) (b s)]

theorem expect_identity (t : Fin (q+1)) (h g : History k K q) :
    S.expect a t (fun _ => 1) (fun _ => 1) h g =
      if cut h t = cut g t then 1 else 0 := by
  let P := S.protocol a
  have he : cut (fun _ : Fin q => (1 : CMatrix (Release k))) t = fun _ => 1 := rfl
  erw [expect,he,inspect,kernel_one,Window.memory,Epoch.value_one,Matrix.one_kronecker_one,
    Matrix.mul_one]
  change ((P.privateMatrix t (S.init a))ᴴ * P.privateMatrix t (S.init a)) (cut h t) (cut g t) = _
  rw [privateMatrix_iso,Matrix.one_apply]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
