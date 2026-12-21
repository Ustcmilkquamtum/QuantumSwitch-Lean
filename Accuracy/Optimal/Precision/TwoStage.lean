import Accuracy.Optimal.Precision.Insertion

/-!
# Suffix isometries and chronological cuts for paired calls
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

structure TwoStage (q : ℕ) (X : Type) [Fintype X] where
  live : Fin (q+1) → Register
  mid : Fin q → Register
  A : (s : Fin q) → Matrix (mid s) (live s.castSucc) ℂ
  B : (s : Fin q) → Matrix (live s.succ) (mid s) ℂ
  finish : Matrix X (live (Fin.last q)) ℂ
  isoA : ∀ s, (A s)ᴴ * A s = 1
  isoB : ∀ s, (B s)ᴴ * B s = 1
  isoEnd : finishᴴ * finish = 1

variable {q : ℕ}

abbrev atA (s : Fin q) := 2*s.val
abbrev atB (s : Fin q) := 2*s.val+1

theorem atA_inj : Injective (atA (q := q)) := by
  intro s t h
  unfold atA at h
  omega

theorem atB_inj : Injective (atB (q := q)) := by
  intro s t h
  unfold atB at h
  omega

namespace TwoStage

variable {X : Type} [Fintype X] (P : TwoStage q X)

def suffix : (s : Fin (q+1)) → Matrix X (P.live s) ℂ :=
  Fin.reverseInduction (motive := fun s => Matrix X (P.live s) ℂ) P.finish
    (fun s M => M * P.B s * P.A s)

def between (s : Fin q) := P.suffix s.succ * P.B s

theorem suffix_last : P.suffix (Fin.last q) = P.finish := by simp [suffix]

theorem suffix_cast (s : Fin q) : P.suffix s.castSucc = P.between s * P.A s := by
  simp [between,suffix]

theorem suffix_iso (s : Fin (q+1)) : (P.suffix s)ᴴ * P.suffix s = 1 := by
  induction s using Fin.reverseInduction with
  | last => rw [P.suffix_last,P.isoEnd]
  | cast i ih =>
    rw [P.suffix_cast,between]
    exact Iso.chain (Iso.chain ih (P.isoB i)) (P.isoA i)

theorem between_iso (s : Fin q) : (P.between s)ᴴ * P.between s = 1 :=
  Iso.chain (P.suffix_iso s.succ) (P.isoB s)

def cut (n : ℕ) : CMatrix X :=
  if h : n/2 < q then
    let s : Fin q := ⟨n/2,h⟩
    if n%2 = 0 then P.suffix s.castSucc * (P.suffix s.castSucc)ᴴ
    else P.between s * (P.between s)ᴴ
  else P.finish * P.finishᴴ

theorem cut_after {n : ℕ} (hn : 2*q ≤ n) : P.cut n = P.finish * P.finishᴴ := by
  rw [cut,dite_eq_right (show ¬ n/2 < q by omega)]

theorem cut_mid (s : Fin q) : P.cut (atB s) = P.between s * (P.between s)ᴴ := by
  have h : atB s / 2 < q := by unfold atB; omega
  have ht : (⟨atB s / 2,h⟩ : Fin q) = s := by apply Fin.ext; change (2*s.val+1)/2 = s.val; omega
  rw [cut,dite_eq_left h]
  dsimp only
  rw [ite_eq_right (show atB s % 2 ≠ 0 by unfold atB; omega),ht]

theorem cut_before (s : Fin (q+1)) :
    P.cut (2*s.val) = P.suffix s * (P.suffix s)ᴴ := by
  by_cases h : 2*s.val/2 < q
  · let i : Fin q := ⟨2*s.val/2,h⟩
    have ht : i.castSucc = s := by apply Fin.ext; change 2*s.val/2 = s.val; omega
    rw [cut,dite_eq_left h]
    change (if 2*s.val%2 = 0 then P.suffix i.castSucc * (P.suffix i.castSucc)ᴴ else _) = _
    rw [ite_eq_left (by omega),ht]
  · have hs : s = Fin.last q := by apply Fin.ext; change s.val = q; omega
    rw [hs,Fin.val_last,P.cut_after le_rfl,P.suffix_last]

theorem cut_A (s : Fin q) : P.cut (atA s) = P.suffix s.castSucc * (P.suffix s.castSucc)ᴴ :=
  P.cut_before s.castSucc

theorem cut_B (s : Fin q) :
    P.cut (atB s+1) = P.suffix s.succ * (P.suffix s.succ)ᴴ := by
  rw [show atB s+1 = 2*s.succ.val by rw [Fin.val_succ]; unfold atB; omega,P.cut_before]

end TwoStage

end QuantumSwitch.Accuracy.Optimal.Precision
