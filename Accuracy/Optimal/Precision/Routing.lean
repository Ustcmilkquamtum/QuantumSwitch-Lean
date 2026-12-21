import Accuracy.Optimal.Precision.Matching

/-!
# Branches of the private protocol

Each branch carries a classical label, a fresh spectator and a new
family of memory registers. A blank release keeps all outcomes in the
private complement. These matrices do not depend on the Haar frames.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 32768

variable {q R : ℕ}

abbrev BankValue (k K R : ℕ) := (D : Bank k K) → CMatrix (D.bundle R)

structure Routing (D : Bank k K) (R : ℕ) where
  label : Register
  next : label → Bank k K
  junk : label → Register
  action : (x : label) →
    Matrix (Release k × junk x × (next x).bundle R) (Raw k × D.bundle R) ℂ

namespace Routing

variable {D : Bank k K} (F : Routing D R)

def arm (x : F.label) (U : CMatrix (Release k)) (V : BankValue k K R) :
    CMatrix (Raw k × D.bundle R) :=
  Iso.back (F.action x) (U ⊗ₖ ((1 : CMatrix (F.junk x)) ⊗ₖ V (F.next x)))

def pull (U : CMatrix (Release k)) (V : BankValue k K R) :
    CMatrix (Raw k × D.bundle R) := ∑ x, F.arm x U V

def Valid : Prop := ∑ x, (F.action x)ᴴ * F.action x = 1

theorem valid_iff : F.Valid ↔ F.pull 1 (fun _ => 1) = 1 := by
  simp only [Valid,pull,arm,Matrix.one_kronecker_one,Iso.back_identity]

end Routing

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (D : Bank k K) (h : D.charge R q q)

abbrev TicketA (R : ℕ) := Option ((a : Tag K) ×
  Option ((r : Bit × Bit) × (c : Bit) × D.Outcome R (aKey a c r.2)))

def nextA : TicketA D R → Bank k K
  | none => D
  | some ⟨_,none⟩ => D
  | some ⟨a,some ⟨r,c,o⟩⟩ => D.change (aKey a c r.2) o

def junkA : TicketA D R → Register
  | none => Register.of (Raw k)
  | some ⟨_,none⟩ => Register.of (Raw k)
  | some ⟨_,some _⟩ => Register.dim k

def actionA (pick : Tag K → Bool) (x : TicketA D R) :
    Matrix (Release k × junkA D x × (nextA D x).bundle R) (Raw k × D.bundle R) ℂ :=
  match x with
  | none => silentOutput k (branch ((S.plan D h).successA S.G S.B) none ⊗ₖ (1 : CMatrix (D.bundle R)))
  | some ⟨a,none⟩ => primaryTest (D.bundle R) (S.matrix D h (primary a)) (pick a)
  | some ⟨a,some ⟨r,c,o⟩⟩ => silentOutput k
      (D.deliver (aKey a c r.2) c r.2 (S.matrix D h (helper a r.1 r.2)) o)

def routeA (pick : Tag K → Bool) : Routing D R where
  label := Register.of (TicketA D R)
  next := nextA D
  junk := junkA D
  action := S.actionA D h pick

abbrev TicketB (R : ℕ) := Option (Option ((b : Bit) × (c : Bit) × D.Outcome R (bKey K c b)))

def nextB : TicketB D R → Bank k K
  | none => D
  | some none => D
  | some (some ⟨b,c,o⟩) => D.change (bKey K c b) o

def junkB : TicketB D R → Register
  | none => Register.of (Raw k)
  | some none => Register.of (Raw k)
  | some (some _) => Register.dim k

def actionB (x : TicketB D R) :
    Matrix (Release k × junkB D x × (nextB D x).bundle R) (Raw k × D.bundle R) ℂ :=
  match x with
  | none => silentOutput k (branch (successB D.By) none ⊗ₖ (1 : CMatrix (D.bundle R)))
  | some none => primaryTest (D.bundle R) (successB D.By none) true
  | some (some ⟨b,c,o⟩) =>
      silentOutput k (D.deliver (bKey K c b) c b (successB D.By (some b)) o)

def routeB (D : Bank k K) (R : ℕ) : Routing D R where
  label := Register.of (TicketB D R)
  next := nextB D
  junk := junkB D
  action := actionB D

omit [NeZero K] in
theorem nextA_charge {m n : ℕ} (hs : D.charge R m n) (x : TicketA D R) :
    (nextA D x).charge R (m+1) n := by
  rcases x with _|⟨a,_|⟨r,c,o⟩⟩
  · exact ⟨fun i => Nat.le_succ_of_le (hs.1 i),hs.2⟩
  · exact ⟨fun i => Nat.le_succ_of_le (hs.1 i),hs.2⟩
  · exact D.change_charge_A hs _ _

omit [NeZero K] in
theorem nextB_charge {m n : ℕ} (hs : D.charge R m n) (x : TicketB D R) :
    (nextB D x).charge R m (n+1) := by
  rcases x with _|(_|⟨b,c,o⟩)
  · exact ⟨hs.1,fun i => Nat.le_succ_of_le (hs.2 i)⟩
  · exact ⟨hs.1,fun i => Nat.le_succ_of_le (hs.2 i)⟩
  · fin_cases b <;> exact D.change_charge_B hs _ _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
