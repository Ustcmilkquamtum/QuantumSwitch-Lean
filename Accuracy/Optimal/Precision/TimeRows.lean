import Accuracy.Optimal.Precision.BeforeCall
import Accuracy.Optimal.Precision.OrderSplit

/-!
# Free rows at deterministic times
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (I : Finset (Fin q)) (v : S.Evidence C a → ℂ)

def uFree := ∑ s ∈ I, S.rowA C a c e s l *ᵥ v

def aFree := ∑ s ∈ I, S.atomA C a c e s l m *ᵥ v

def bFree := ∑ r ∈ I, S.deltaB C a F c e r m *ᵥ v

def uDerivative := ∑ r ∈ I, S.deltaU C a F c e r l *ᵥ v

def wFree (I J : Finset (Fin q)) (v : S.Evidence C a → ℂ) :=
  S.uFree C a c e l I (S.bFree C a F c e m J v)

/-- The first ordered row. -/
def orderedFree :=
  ∑ t ∈ I, (k:ℂ)⁻¹ • ∑ l, S.atomB C a c e t l m *ᵥ
    S.uFree C a c e l (Finset.Iic t) v

/-- The reverse ordered row. -/
def reverseFree :=
  ∑ t ∈ I, (k:ℂ)⁻¹ • ∑ l, S.rowB C a c e t l *ᵥ
    S.aFree C a c e l m (Finset.Iic t) v

theorem uFree_past (h : c ≠ e) {t : ℕ}
    (hi : ∀ i ∈ I, atA i < t) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past t (S.uFree C a c e l I v) :=
  Filtration.Past.sum _ (fun i he =>
    ((S.rowA_mark C a F c e i l h).new (hv.mono (Nat.zero_le _))).next.mono (hi i he))

theorem aFree_past (h : c ≠ e) {t : ℕ}
    (hi : ∀ i ∈ I, atA i < t) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past t (S.aFree C a c e l m I v) :=
  Filtration.Past.sum _ (fun i he =>
    ((S.mark_left C a F c e i l m 1 h).new (hv.mono (Nat.zero_le _))).next.mono (hi i he))

theorem bFree_past (h : c ≠ e) {t : ℕ}
    (hi : ∀ i ∈ I, atB i < t) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past t (S.bFree C a F c e m I v) :=
  Filtration.Past.sum _ (fun i he =>
    ((S.deltaB_mark C a F c e i m h).new (hv.mono (Nat.zero_le _))).next.mono (hi i he))

theorem uDerivative_past {t : ℕ}
    (hi : ∀ i ∈ I, atB i < t) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past t (S.uDerivative C a F c e l I v) := by
  refine Filtration.Past.sum _ fun i he => ?_
  exact (((S.law C a F).siteB i).adapted
    ((S.staged C a).second (dB (U K) F c e l) i)).past (hi i he) (hv.mono (Nat.zero_le _))

theorem timeA_earlier (i j : Fin q) (h : i ≤ j) : atA i < atB j := by
  unfold atA atB; omega

theorem timeB_earlier (i j : Fin q) (h : i < j) : atB i < atA j := by
  unfold atA atB; omega

theorem timeB_strict (i j : Fin q) (h : i < j) : atB i < atB j := by
  unfold atB; omega

theorem wFree_before (h : c ≠ e) (t : Fin q) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past (atB t)
      (S.wFree C a F c e l m (Finset.Iic t) (Finset.Iio t) v) := by
  have hd := S.bFree_past C a F c e m (Finset.Iio t) v h
    (fun i hi => timeB_strict i t (Finset.mem_Iio.mp hi)) hv
  exact Filtration.Past.sum _ fun i hi =>
    (S.rowA_mark C a F c e i l h).after.past (timeA_earlier i t (Finset.mem_Iic.mp hi)) hd

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
