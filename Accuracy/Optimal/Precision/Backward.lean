import Accuracy.Optimal.Precision.Pipe

/-!
# Closing one environment entry on a private history

An identity on the newly released A register gives the very same
pullback for every choice of which auxiliary label is exposed. This
also holds with an arbitrary terminal probe on each live bank.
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
open Moments Pipe

variable {m n q R : ℕ}

abbrev Sheet (k K R : ℕ) := (D : Bank k K) → CMatrix (Raw k × D.bundle R)

def pay (B : Sheet k K R) (e f : Env k K) : BankValue k K R :=
  fun D => if e.1 = f.1 then port (B D) e.2 f.2 else 0

theorem Epoch.step_pay (E : Epoch k K) (F : E.Flow R) (e f : Env k K)
    (U : CMatrix (Release k)) (V : BankValue k K R) (B : Sheet k K R)
    (hB : ∀ i, (F i).pull U V = B (E.bank i)) :
    port (Iso.back (E.step F) (U ⊗ₖ (E.advance F).value V)) e f = E.value (pay B e f) := by
  rw [Epoch.step_back]
  rcases e with ⟨r,a⟩
  rcases f with ⟨s,b⟩
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hi : i = j
  · subst j
    by_cases hr : r = s
    · subst s
      simp [Iso.perm,Pipe.port,prior,pay,value,hB]
    · have hh : (r,i) ≠ (s,i) := by simp [hr]
      simp [Iso.perm,Pipe.port,prior,pay,value,hr,Matrix.blockDiagonal'_apply_ne _ _ _ hh]
  · have hh : (r,i) ≠ (s,j) := by simp [hi]
    simp [Iso.perm,Pipe.port,prior,value,Matrix.blockDiagonal'_apply_ne _ _ _ hh,
      Matrix.blockDiagonal'_apply_ne _ _ _ hi]

namespace Setting
variable [NeZero k] [NeZero K] (S : Setting k K q R)

def invoiceA (a : Option (Tag K)) (U : CMatrix (Release k)) (V : BankValue k K R) :
    Sheet k K R := by
  classical
  exact fun D => if h : D.charge R q q then (S.routeA D h (picks a)).pull U V else 0

def invoiceB (V : BankValue k K R) : Sheet k K R :=
  fun D => (routeB D R).pull 1 V

theorem invoiceA_irrel (a b : Option (Tag K)) (V : BankValue k K R) :
    S.invoiceA a 1 V = S.invoiceA b 1 V := by
  funext D
  by_cases h : D.charge R q q
  · simp only [invoiceA,dite_eq_left h,pull_A,testEffect_one]
  · simp [invoiceA,h]

end Setting

namespace Window
variable [NeZero k] [NeZero K] (P : Window k K R m n)
  (S : Setting k K q R) (hm : m ≤ q) (hn : n ≤ q)

theorem port_A (a : Option (Tag K)) (e f : Env k K) (U : CMatrix (Release k))
    (V : BankValue k K R) :
    port (Iso.back (P.runA S hm hn a) (U ⊗ₖ (P.advanceA S hm hn a).memory V)) e f =
      P.memory (pay (S.invoiceA a U V) e f) := by
  apply P.epoch.step_pay (P.first S hm hn a)
  exact fun i => by simp [first,Setting.invoiceA,P.allowed hm hn i]

omit [NeZero K] in
theorem port_B (e f : Env k K) (V : BankValue k K R) :
    port (Iso.back P.runB (P.advanceB.memory V)) e f =
      P.memory (pay (Setting.invoiceB V) e f) := by
  rw [runB, memory, Epoch.close_back]
  exact P.epoch.step_pay P.second e f 1 V _ fun _ => rfl

end Window

end QuantumSwitch.Accuracy.Optimal.Precision
